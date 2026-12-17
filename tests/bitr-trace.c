/*
Copyright (c) the Selfie Project authors. All rights reserved.
Please see the AUTHORS file for details. Use of this source code is
governed by a BSD license that can be found in the LICENSE file.

Selfie is a project of the Computational Systems Group at the
Department of Computer Sciences of the University of Salzburg
in Austria. For further information and code please refer to:

selfie.cs.uni-salzburg.at

The checker of the traces of bitr's loop. A trace is a run of the loop on
a formula as a file, see trace() in tools/bitr.c. The checker replays it
and trusts nothing but the formula: a region that the trace says is empty
must violate the clause the trace names, a literal that the trace says a
clause makes true must be the one open literal of that clause with no true
literal, and a region that the trace says is full must satisfy all
clauses. A clause that the trace says was learned must follow from the
clauses before it: with all its literals false, making true what clauses
imply must end in a clause that is violated. A trace names the clauses a
learned clause follows from, in the order in which each implies a literal
and the last is violated; then nothing is looked for, and checking takes
less than the run did. Where it names none, all clauses are looked at.
What clauses imply with nothing supposed is true in all worlds and stays
while a learned clause is checked. The count is then the sum
over the full regions, and exact unless the trace has regions that were
not looked at. After a restart the run begins again and so does the count;
the learned clauses stay, since they follow whatever the run. After a
jump back to a region, what the trace said of that region since it was
split is void, and the region follows again.

The checker is built on bitr.h, which is tools/bitr.c with its main
renamed, and uses its formula and its counts, not its loop or its bracket.
*/

// -----------------------------------------------------------------
// ---------------------------- CHECKER ----------------------------
// -----------------------------------------------------------------

uint64_t replay_character();
void     skip_replay_blanks();
uint64_t scan_replay_number();
uint64_t scan_replay_literal();
uint64_t scan_replay_clause();
void     replay_error(char* message);

void check_empty(uint64_t clause);
void check_unit(uint64_t literal, uint64_t clause);
void check_full();

uint64_t look_at_clause(uint64_t clause);
uint64_t propagate_to_conflict();
uint64_t follow_hints();
void     scan_hints();
void     check_learned();
void     replay_learned();
void     replay_jump();

uint64_t replay_implied();
uint64_t replay_split();
void     replay();

// ------------------------ GLOBAL VARIABLES -----------------------

char* replay_name = (char*) 0;

char*    replay_text = (char*) 0; // trace file in memory
uint64_t replay_size = 0;         // in bytes
uint64_t replay_pos  = 0;         // current character
uint64_t replay_line = 1;         // current line number

uint64_t* replayed_worlds = (uint64_t*) 0; // worlds in the full regions of the trace

uint64_t* saved_trail   = (uint64_t*) 0; // the region, while a learned clause is checked
uint64_t* learned_check = (uint64_t*) 0; // the learned clause being checked

uint64_t* hints = (uint64_t*) 0; // the clauses that the next learned clause is said to follow from

uint64_t number_of_hints = 0;

uint64_t replay_assumed = 0; // literals supposed on the way to the region
uint64_t replay_base    = 0; // literals on the trail that clauses imply with nothing supposed: true in all worlds

uint64_t replayed_clauses  = 0; // learned clauses checked
uint64_t replayed_by_hints = 0; // of which by the clauses they are said to follow from
uint64_t replayed_restarts = 0; // restarts

uint64_t replay_restarting = 0; // the trace begins again

uint64_t replay_depth   = 0; // number of splits on the way to the region
uint64_t replay_jumping = 0; // the trace goes back to a region
uint64_t replay_target  = 0; // that many splits deep
uint64_t replayed_jumps = 0; // jumps

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ---------------------------- CHECKER ----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t replay_character() {
  if (replay_pos < replay_size)
    return load_character(replay_text, replay_pos);
  else
    // the end of the file
    return 0;
}

void skip_replay_blanks() {
  uint64_t c;

  // blanks and ends of lines: 32 and 10

  c = replay_character();

  while (1) {
    if (c == 10)
      replay_line = replay_line + 1;
    else if (c != 32)
      return;

    replay_pos = replay_pos + 1;

    c = replay_character();
  }
}

uint64_t scan_replay_number() {
  uint64_t c;
  uint64_t n;

  c = replay_character();

  if (c < '0')
    replay_error("number expected");
  else if (c > '9')
    replay_error("number expected");

  n = 0;

  while (c >= '0') {
    if (c > '9')
      return n;

    n = n * 10 + c - '0';

    replay_pos = replay_pos + 1;

    c = replay_character();
  }

  return n;
}

uint64_t scan_replay_literal() {
  uint64_t negative;
  uint64_t variable;

  skip_replay_blanks();

  negative = 0;

  if (replay_character() == '-') {
    negative = 1;

    replay_pos = replay_pos + 1;
  }

  variable = scan_replay_number();

  if (variable == 0)
    replay_error("no variable");
  else if (variable > number_of_variables)
    replay_error("no variable");

  return 2 * (variable - 1) + negative;
}

uint64_t scan_replay_clause() {
  uint64_t clause;

  skip_replay_blanks();

  clause = scan_replay_number();

  if (clause == 0)
    replay_error("no clause");
  else if (clause > number_of_all_clauses)
    replay_error("no clause");

  return clause - 1;
}

void replay_error(char* message) {
  printf("%s: %s in line %lu of %s\n", selfie_name, message, replay_line, replay_name);

  exit(EXITCODE_SCANNERERROR);
}

void check_empty(uint64_t clause) {
  uint64_t i;

  // the region violates the clause: all its literals are false

  i = *(clause_starts + clause);

  while (i < *(clause_starts + clause + 1)) {
    if (literal_value(*(clause_literals + i)) != VALUE_FALSE)
      replay_error("region is not empty by the clause");

    i = i + 1;
  }
}

void check_unit(uint64_t literal, uint64_t clause) {
  uint64_t i;
  uint64_t found;

  // the clause makes the literal true: the literal is open and in the
  // clause, and all other literals of the clause are false

  found = 0;

  i = *(clause_starts + clause);

  while (i < *(clause_starts + clause + 1)) {
    if (*(clause_literals + i) == literal) {
      if (literal_value(literal) != VALUE_OPEN)
        replay_error("literal is not open");

      found = 1;
    } else if (literal_value(*(clause_literals + i)) != VALUE_FALSE)
      replay_error("clause does not make the literal true");

    i = i + 1;
  }

  if (found == 0)
    replay_error("literal is not in the clause");
}

void check_full() {
  uint64_t clause;
  uint64_t i;
  uint64_t satisfied;

  // the region satisfies all clauses: each has a true literal

  clause = 0;

  // the clauses of the formula: the learned ones follow from them
  while (clause < number_of_clauses) {
    satisfied = 0;

    i = *(clause_starts + clause);

    while (i < *(clause_starts + clause + 1)) {
      if (literal_value(*(clause_literals + i)) == VALUE_TRUE)
        satisfied = 1;

      i = i + 1;
    }

    if (satisfied == 0)
      replay_error("region is not full");

    clause = clause + 1;
  }
}

uint64_t look_at_clause(uint64_t clause) {
  uint64_t i;
  uint64_t literal;
  uint64_t value;
  uint64_t open;
  uint64_t unit;

  // a clause with no true and no open literal is violated: returns 1; a
  // clause with no true and one open literal makes that literal true

  open = 0;
  unit = 0;

  i = *(clause_starts + clause);

  while (i < *(clause_starts + clause + 1)) {
    literal = *(clause_literals + i);

    value = literal_value(literal);

    if (value == VALUE_TRUE)
      return 0;
    else if (value == VALUE_OPEN) {
      open = open + 1;

      unit = literal;
    }

    i = i + 1;
  }

  if (open == 0)
    return 1;
  else if (open == 1)
    assign_literal(unit);

  return 0;
}

uint64_t propagate_to_conflict() {
  uint64_t clause;
  uint64_t before;
  uint64_t changed;

  // makes true what clauses imply until a clause is violated, and returns
  // 1, or until no clause implies anything more, and returns 0; for a
  // learned clause that names no clauses it follows from: all clauses are
  // looked at, again and again, which is simple and slow

  changed = 1;

  while (changed) {
    changed = 0;

    clause = 0;

    while (clause < number_of_all_clauses) {
      before = trail_size;

      if (look_at_clause(clause))
        return 1;

      if (trail_size != before)
        changed = 1;

      clause = clause + 1;
    }
  }

  return 0;
}

uint64_t follow_hints() {
  uint64_t i;
  uint64_t before;

  // each of the clauses named implies a literal, in their order, until one
  // is violated: returns 1; no clause is looked for

  i = 0;

  while (i < number_of_hints) {
    before = trail_size;

    if (look_at_clause(*(hints + i)))
      return 1;

    if (trail_size == before)
      replay_error("a clause named implies nothing");

    i = i + 1;
  }

  return 0;
}

void scan_hints() {
  uint64_t c;

  // the clauses that the next learned clause follows from, and 0

  number_of_hints = 0;

  skip_replay_blanks();

  c = replay_character();

  while (c != '0') {
    if (number_of_hints > number_of_variables)
      replay_error("too many clauses named");

    *(hints + number_of_hints) = scan_replay_clause();

    number_of_hints = number_of_hints + 1;

    skip_replay_blanks();

    c = replay_character();
  }

  // the 0
  replay_pos = replay_pos + 1;
}

void check_learned() {
  uint64_t size;
  uint64_t saved;
  uint64_t i;
  uint64_t c;
  uint64_t literal;
  uint64_t tautology;

  // a learned clause, its literals and 0: it follows from the clauses so
  // far, whatever the region, and is a clause as the others from here on

  size = 0;

  skip_replay_blanks();

  c = replay_character();

  while (c != '0') {
    if (size > number_of_variables)
      replay_error("learned clause is too long");

    *(learned_check + size) = scan_replay_literal();

    size = size + 1;

    skip_replay_blanks();

    c = replay_character();
  }

  // the 0
  replay_pos = replay_pos + 1;

  // the region is put aside, but for what clauses imply with nothing
  // supposed, which is true in all worlds

  saved = trail_size;

  i = replay_base;

  while (i < saved) {
    *(saved_trail + i) = *(trail + i);

    i = i + 1;
  }

  unassign_to(replay_base);

  tautology = 0;

  i = 0;

  while (i < size) {
    literal = *(learned_check + i);

    if (literal_value(literal) == VALUE_OPEN)
      assign_literal(negation(literal));
    else if (literal_value(literal) == VALUE_TRUE)
      // the clause has a literal and its negation
      tautology = 1;

    i = i + 1;
  }

  if (tautology == 0) {
    if (number_of_hints > 0) {
      if (follow_hints() == 0)
        replay_error("learned clause does not follow from the clauses named");

      replayed_by_hints = replayed_by_hints + 1;
    } else if (propagate_to_conflict() == 0)
      replay_error("learned clause does not follow");
  }

  number_of_hints = 0;

  unassign_to(replay_base);

  i = replay_base;

  while (i < saved) {
    assign_literal(*(saved_trail + i));

    i = i + 1;
  }

  add_clause(learned_check, size);

  replayed_clauses = replayed_clauses + 1;
}

void replay_learned() {
  // the clauses learned before the next region

  skip_replay_blanks();

  while (or(replay_character() == 'l', replay_character() == 'h')) {
    if (replay_character() == 'h') {
      replay_pos = replay_pos + 1;

      scan_hints();
    } else {
      replay_pos = replay_pos + 1;

      check_learned();
    }

    skip_replay_blanks();
  }
}

void replay_jump() {
  // after a region: the clauses learned from it, and a jump, if there is one

  replay_learned();

  if (replay_character() == 'j') {
    replay_pos = replay_pos + 1;

    skip_replay_blanks();

    replay_target = scan_replay_number();

    replay_jumping = 1;

    replayed_jumps = replayed_jumps + 1;
  }
}

uint64_t replay_implied() {
  uint64_t event;
  uint64_t literal;

  // the literals that make the region smaller without splitting it, there
  // may be as many as variables, and returns the event after them

  while (1) {
    replay_learned();

    event = replay_character();

    replay_pos = replay_pos + 1;

    if (event == 'u') {
      literal = scan_replay_literal();

      check_unit(literal, scan_replay_clause());

      assign_literal(literal);

      if (replay_assumed == 0)
        replay_base = trail_size;
    } else if (event == 'p') {
      literal = scan_replay_literal();

      if (literal_value(literal) != VALUE_OPEN)
        replay_error("literal is not open");

      // the half in which the literal is false is not looked at
      *(replayed_worlds + 2) = 0;

      assign_literal(literal);

      replay_assumed = replay_assumed + 1;
    } else
      return event;
  }
}

uint64_t replay_split() {
  uint64_t literal;
  uint64_t split;
  uint64_t assumed;
  uint64_t mantissa;
  uint64_t exponent;
  uint64_t exact;

  // replays the two halves of the region; returns 1 if the trace jumps
  // back to the region, which then follows again

  literal = scan_replay_literal();

  if (literal_value(literal) != VALUE_OPEN)
    replay_error("literal is not open");

  split   = trail_size;
  assumed = replay_assumed;

  // the count so far, in case the trace jumps back to this region
  mantissa = *replayed_worlds;
  exponent = *(replayed_worlds + 1);
  exact    = *(replayed_worlds + 2);

  replay_depth = replay_depth + 1;

  replay_assumed = assumed + 1;

  assign_literal(literal);

  replay();

  unassign_to(split);

  replay_jump();

  if (replay_restarting == 0)
    if (replay_jumping == 0) {
      assign_literal(negation(literal));

      replay();

      unassign_to(split);

      replay_jump();
    }

  replay_depth = replay_depth - 1;

  replay_assumed = assumed;

  if (replay_base > split)
    replay_base = split;

  if (replay_restarting == 0)
    if (replay_jumping) {
      if (replay_target > replay_depth + 1)
        replay_error("jump to a region that is not there");
      else if (replay_target == replay_depth + 1) {
        // this region again: what was counted in it is void
        replay_jumping = 0;

        *replayed_worlds       = mantissa;
        *(replayed_worlds + 1) = exponent;
        *(replayed_worlds + 2) = exact;

        return 1;
      }
    }

  return 0;
}

void replay() {
  uint64_t event;
  uint64_t mark;
  uint64_t assumed;
  uint64_t again;

  // replays the events of one region and of all regions it is split into.
  // Only a split is a call: a trace may have more implied literals, and
  // more jumps back to a region, than there is stack for

  mark    = trail_size;
  assumed = replay_assumed;

  again = 1;

  while (again) {
    again = 0;

    event = replay_implied();

    if (event == 'r')
      // a restart: the regions that are open are given up
      replay_restarting = 1;
    else if (event == 'e')
      check_empty(scan_replay_clause());
    else if (event == 'f') {
      check_full();

      count_add(replayed_worlds, count_of_power(open_variables()));
    } else if (event == 'o')
      // a region not looked at: the count is a lower bound
      *(replayed_worlds + 2) = 0;
    else if (event == 's')
      again = replay_split();
    else
      replay_error("event expected");
  }

  replay_assumed = assumed;

  unassign_to(mark);

  if (replay_base > mark)
    replay_base = mark;
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ----------------------------- MAIN ------------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

int main(int argc, char** argv) {
  init_selfie((uint64_t) argc, (uint64_t*) argv);

  init_library();

  if (number_of_remaining_arguments() != 2)
    return exit_selfie(EXITCODE_BADARGUMENTS, " formula trace");

  load_formula(get_argument());

  replay_name = get_argument();

  replay_text = (char*) read_whole_file(replay_name);
  replay_size = model_size;
  replay_pos  = 0;
  replay_line = 1;

  replayed_worlds = new_count(0);

  saved_trail   = smalloc(number_of_variables * sizeof(uint64_t));
  learned_check = smalloc((number_of_variables + 1) * sizeof(uint64_t));

  hints = smalloc((number_of_variables + 2) * sizeof(uint64_t));

  replay();

  // the clauses learned from the last region
  replay_learned();

  if (replay_character() == 'r') {
    // a restart after the last region
    replay_pos = replay_pos + 1;

    replay_restarting = 1;
  }

  while (replay_restarting) {
    // the run begins again, with the clauses learned so far

    replay_restarting = 0;

    replayed_restarts = replayed_restarts + 1;

    unassign_to(0);

    replay_base = 0;

    replayed_worlds = new_count(0);

    replay();

    replay_learned();

    if (replay_character() == 'r') {
      replay_pos = replay_pos + 1;

      replay_restarting = 1;
    }
  }

  if (replay_pos < replay_size)
    replay_error("end of trace expected");

  printf("%s: %s replays to count ", selfie_name, replay_name);
  print_count(replayed_worlds);
  printf(" of ");
  print_count(count_of_power(number_of_variables));
  printf(" worlds, with %lu learned clauses that follow, after %lu restarts and %lu jumps\n", replayed_clauses, replayed_restarts, replayed_jumps);
  printf("%s: %lu of the learned clauses follow from the clauses named\n", selfie_name, replayed_by_hints);

  return EXITCODE_NOERROR;
}
