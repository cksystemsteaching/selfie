/*
Copyright (c) the Selfie Project authors. All rights reserved.
Please see the AUTHORS file for details. Use of this source code is
governed by a BSD license that can be found in the LICENSE file.

Selfie is a project of the Computational Systems Group at the
Department of Computer Sciences of the University of Salzburg
in Austria. For further information and code please refer to:

selfie.cs.uni-salzburg.at

Bitr is a bounded model checker for BTOR2 models in C*, on one
principle: every question it answers is a count, and its one solver is
a loop that brackets a set of cases and splits it where the bracket is
undecided. See bitr.md for the principle, the theorem, and the switches.

Bitr reads BTOR2 and nothing else: models come from rotor, programs and
input enter only as initial state through its loaders. It has, in this
order, a parser for the BTOR2 subset rotor emits; loaders that put an
ELF binary into the code and data segments and a file onto the input
tape of a model; a concrete simulator that runs a model step by step
until it halts, hits a bad state, or violates a constraint; a
bit-blaster from BTOR2 to an and-inverter graph with constant folding
and structural hashing; the arithmetic of counts; the reference, which
counts by running the simulator on every value of declared bits; the
loop, with its bracket, its estimate, a ledger, and a trace; a bounded
model checker that follows the control flow of the model path by path
and asks the loop only where a path forks or may reach a bad state;
and a prover that one model undoes another, by cases over all choices
the two models make. The model data structure and the evaluator are
tools/btor2.h, shared with rotor.

Usage: bitr model.btor2 [ -l binary ] [ -i file ] [ -k steps ] [ -p ]
       bitr model.btor2 [ -l binary ] -bmc steps [ -all ] [ -w file ] [ -dimacs prefix limit ] [ -v ]
       bitr model.btor2 [ -l binary ] -bmc steps -count [ -ledger ] { -over state index bits | -fix state index value | -zero state }
       bitr model.btor2 -identity inverse.btor2 [ -k steps ] [ -all ] [ -v ]
       bitr model.btor2 [ -l binary ] [ -k steps ] { -over state index bits | -fix state index value | -zero state } [ -v ]
       bitr -cnf formula { -first | -count | -reference | -O0 | -O switch | -no switch | -trace file }
       bitr -sat formula

-l loads the code and data of binary into the model's code and data
segment states, checking them against words the model holds already;
-i puts file onto the model's input tape (RISC-R) or input buffer
(RISC-U); -k bounds the number of steps; -p prints the program counter
at every step. Bitr reports the first bad state or violated constraint
and the number of instructions executed until then.

-bmc checks all inputs at once: state that the model leaves
uninitialized and no loader fills is open. Bitr reports the first
bad state reachable within the given number of steps with an input
that reaches it, which -w writes to a file to replay in an emulator;
-all reports a bad state for every such input and whether all other
inputs halt; -dimacs writes each formula with at most limit variables
as prefix-n.cnf; -v reports progress.

-identity proves that steps of the model followed by as many steps
of the inverse model lead back to the state they started in, for
every state that satisfies the constraints of the model and is not
bad; the models share their states by name. One step is the default.
Bitr reports the first state it finds not restored, with -all all.

-over, -fix, and -zero declare the open bits of a model and have the
reference count the worlds in which a bad state is reached: the lowest
bits of an element counted over, an element fixed to a value, all
other bits of a state zero. An open state that is not declared is
refused. With -bmc and -count the model checker counts these worlds
instead, by paths and regions, and the worlds of the paths that reach
the bound are reported as open. With -ledger it also counts the worlds
that halt and that violate a constraint, and checks that these and the
bad and the open worlds are all worlds, each once; that costs a count
of the worlds that reach no bad state, which can be the harder one.

-cnf runs the loop on a formula in DIMACS format and reports the count
of its worlds, or with -first whether it has one; -reference counts by
enumeration; -O and -no turn a switch of the loop on and off, also for
-bmc and -identity, and -O0 all of them off; -trace writes the run as a
file that tests/bitr-trace.c replays. -sat is -cnf with -first.

What bitr does, logically, is unroll the model, make a formula over bits
of it, and count the worlds in which it is true by a truth table. With
-no fork -no loop -no fold -no hash -no cancel it does just that: one
path on which the model is unrolled as it is, every operator as gates,
and every question to a truth table over the inputs of its formula.
Every other switch is a way of not doing one of the three; see bitr.md.
*/

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ----------------------------- BITR ------------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

// -----------------------------------------------------------------
// ---------------------------- PARSER -----------------------------
// -----------------------------------------------------------------

uint64_t* read_whole_file(char* name);

uint64_t  model_character();
void      next_model_character();
void      skip_blanks();
uint64_t  at_end_of_line();
void      skip_line();
char*     scan_token();
char*     scan_comment();

uint64_t  parse_decimal(char* token);
uint64_t  parse_hexadecimal(char* token);
uint64_t  parse_binary(char* token);

uint64_t* line_of_nid(uint64_t nid);
void      set_line_of_nid(uint64_t nid, uint64_t* line);
uint64_t* line_of_token(char* token);

uint64_t  sort_bits(uint64_t* sid);
uint64_t  is_wide(uint64_t* line);
uint64_t  number_of_words(uint64_t bits);
uint64_t  bits_of_word(uint64_t bits, uint64_t i);
uint64_t* sid_of_bits(uint64_t bits);
uint64_t* new_words(uint64_t* sid);
uint64_t* line_of_words(uint64_t* sid, uint64_t* words);
uint64_t* word_of(uint64_t* line, uint64_t i);
uint64_t* zero_word(uint64_t bits);
uint64_t* bits_of_line(uint64_t* line, uint64_t from, uint64_t bits);
uint64_t  digit_of(uint64_t c, uint64_t base);
uint64_t* wide_constant(char* op, uint64_t* sid, char* token);
uint64_t* word_constant(char* op, uint64_t* sid, char* token, char* comment);
char*     symbol_of_word(char* symbol, uint64_t bits, uint64_t i);
uint64_t* word_input(char* op, uint64_t* sid, char* symbol, char* comment);
uint64_t* word_transition(char* op, uint64_t* sid, uint64_t* state, uint64_t* value, char* comment);
uint64_t* word_bitwise(char* op, uint64_t* sid, uint64_t* left, uint64_t* right, char* comment);
uint64_t* word_sum(uint64_t* sid, uint64_t* left, uint64_t* right, uint64_t carry_in);
uint64_t* word_unary(char* op, uint64_t* sid, uint64_t* arg, char* comment);
uint64_t* fill_word(uint64_t* bit, uint64_t bits);
uint64_t* word_right(uint64_t* sid, uint64_t* line, uint64_t by, uint64_t* bit);
uint64_t* word_left(uint64_t* sid, uint64_t* high, uint64_t* low, uint64_t by);
uint64_t* word_slice(uint64_t* sid, uint64_t* arg, uint64_t u, uint64_t l, char* comment);
uint64_t* word_ext(char* op, uint64_t* sid, uint64_t* arg, uint64_t w, char* comment);
uint64_t* word_ite(uint64_t* sid, uint64_t* condition, uint64_t* left, uint64_t* right, char* comment);
uint64_t* word_equal(uint64_t* left, uint64_t* right);
uint64_t* word_less(uint64_t* left, uint64_t* right, char* op);
uint64_t* word_compare(char* op, uint64_t* left, uint64_t* right);
uint64_t  constant_amount(uint64_t* line);
uint64_t* word_moved(char* op, uint64_t* line, uint64_t by, uint64_t* sign);
uint64_t* word_shift(char* op, uint64_t* line, uint64_t* amount);
uint64_t* half_word(uint64_t* line, uint64_t i);
uint64_t* word_product(uint64_t* sid, uint64_t* left, uint64_t* right);
uint64_t  is_comparison_op(char* op);
uint64_t* word_binary(char* op, uint64_t* sid, uint64_t* left, uint64_t* right, char* comment);
uint64_t* word_property(char* op, uint64_t* arg, char* symbol, char* comment);

void      number_nids();
uint64_t* ones_of(uint64_t* sid);
uint64_t* parse_derived(char* token);

char*     canonical_op(char* token);

void      parse_error(char* message);
void      parse_model();

// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t READ_CHUNK = 1048576; // 1MB per read

// ------------------------ GLOBAL VARIABLES -----------------------

char*    model_name = (char*) 0;

char*    model_text = (char*) 0; // model file in memory
uint64_t model_size = 0;         // in bytes

uint64_t characters_read = 0; // of all files, as work
uint64_t model_pos  = 0;         // current character
uint64_t model_line = 1;         // current line number

uint64_t* word_sids = (uint64_t*) 0; // per number of bits, at most 64: the sort of words of so many bits, if any

uint64_t* nid_lines = (uint64_t*) 0; // line of each nid
uint64_t  nid_limit = 0;             // size of nid_lines
uint64_t  max_nid   = 0;

uint64_t* nid_after = (uint64_t*) 0; // per nid: the next nid with a line, if linked

uint64_t* init_lines = (uint64_t*) 0; // init line of each state nid

uint64_t number_of_sorts      = 0;
uint64_t number_of_states     = 0;
uint64_t number_of_inits      = 0;
uint64_t number_of_nexts      = 0;
uint64_t number_of_bads       = 0;
uint64_t number_of_constraints = 0;

// -----------------------------------------------------------------
// ---------------------------- LOADERS ----------------------------
// -----------------------------------------------------------------

uint64_t* find_state(char* symbol);
uint64_t  array_elements(uint64_t* state_nid);
uint64_t  array_element_size(uint64_t* state_nid);

void load_words(uint64_t* state_nid, uint64_t start, uint64_t size, uint64_t binary);
void load_binary(char* name);
void load_input(char* name);

void load_files();

// ------------------------ GLOBAL VARIABLES -----------------------

char* binary_file = (char*) 0;
char* input_file  = (char*) 0;

uint64_t loaded_words   = 0;
uint64_t checked_words  = 0;
uint64_t mismatched_words = 0;

// -----------------------------------------------------------------
// --------------------------- SIMULATOR ---------------------------
// -----------------------------------------------------------------

void     init_states();
uint64_t check_properties();
uint64_t simulate();

void collect_lines();

void     link_nids();
uint64_t next_nid(uint64_t nid);

uint64_t* violated_property();

void apply_nexts();
void skip_nexts();

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t max_steps   = 0; // bound on steps, 0 for none
uint64_t printing_pc = 0; // print pc at every step

uint64_t* pc_state_nid = (uint64_t*) 0;

char* OP_OUTPUT = (char*) 0; // output lines name a value

// a model as a record, for a proof about two models

uint64_t MODEL_RECORD_SIZE = 22;

// the next, state, and property lines of the current model, collected once

uint64_t* next_lines     = (uint64_t*) 0;
uint64_t* state_lines    = (uint64_t*) 0;
uint64_t* property_lines = (uint64_t*) 0;

uint64_t number_of_next_lines     = 0;
uint64_t number_of_state_lines    = 0;
uint64_t number_of_property_lines = 0;

// the next lines that the model checker steps: with cone, of the states that
// a bad state or a constraint depends on, after any number of steps

uint64_t* step_lines = (uint64_t*) 0;

uint64_t number_of_step_lines = 0;

uint64_t* line_needed  = (uint64_t*) 0; // per nid: a bad state or a constraint depends on the line
uint64_t* needed_lines = (uint64_t*) 0; // those lines that were not looked at yet

uint64_t number_of_needed_lines = 0;

void need_line(uint64_t* line);
void need_arguments(uint64_t* line);
void find_step_lines();

// -----------------------------------------------------------------
// -------------------------- BIT BLASTER --------------------------
// -----------------------------------------------------------------

uint64_t  run_size(uint64_t kind, uint64_t size);
void      run_count(uint64_t kind, uint64_t words);
void      run_again();
uint64_t  run_at_bound(uint64_t kind, uint64_t steps_left);
void      run_step(uint64_t steps_left);
uint64_t* extend_words(uint64_t* words, uint64_t used, uint64_t new_size);
void      clear_words(uint64_t* words, uint64_t from, uint64_t to);
uint64_t* grow_words(uint64_t* words, uint64_t old_size, uint64_t new_size);

void     init_aig();
uint64_t aig_not(uint64_t l);
uint64_t aig_known(uint64_t l);
uint64_t aig_new_node(uint64_t left, uint64_t right);
uint64_t aig_input();
uint64_t aig_is_input(uint64_t node);
uint64_t aig_hash(uint64_t a, uint64_t b);
void     aig_rehash();
uint64_t aig_and(uint64_t a, uint64_t b);
uint64_t aig_or(uint64_t a, uint64_t b);
uint64_t aig_or_ands(uint64_t a, uint64_t b, uint64_t c, uint64_t d);
uint64_t aig_xor(uint64_t a, uint64_t b);
uint64_t aig_mux(uint64_t s, uint64_t a, uint64_t b);

void      init_bit_vectors();
uint64_t  bv_width(uint64_t* bv);
uint64_t  bv_lit(uint64_t* bv, uint64_t i);
void      bv_set(uint64_t* bv, uint64_t i, uint64_t l);
uint64_t* bv_new(uint64_t w);
uint64_t  bv_hash(uint64_t* bv);
uint64_t  bv_equal(uint64_t* a, uint64_t* b);
void      bv_rehash();
uint64_t* bv_intern(uint64_t* bv);
uint64_t* bv_constant(uint64_t value, uint64_t w);
uint64_t  bv_is_constant(uint64_t* a);
uint64_t  bv_value(uint64_t* a);
uint64_t* bv_fresh(uint64_t w);
uint64_t* bv_bool(uint64_t l);
uint64_t* bv_not(uint64_t* a);
uint64_t* bv_bitwise(uint64_t* a, uint64_t* b, uint64_t op);
uint64_t* bv_ite(uint64_t c, uint64_t* a, uint64_t* b);
uint64_t* bv_add(uint64_t* a, uint64_t* b, uint64_t carry);
uint64_t* bv_sub(uint64_t* a, uint64_t* b);
uint64_t* bv_neg(uint64_t* a);
uint64_t  bv_eq(uint64_t* a, uint64_t* b);
uint64_t  bv_uge(uint64_t* a, uint64_t* b, uint64_t is_signed);
uint64_t* bv_shift(uint64_t* a, uint64_t* s, uint64_t kind);
uint64_t* bv_mul(uint64_t* a, uint64_t* b);
uint64_t* bv_udivrem(uint64_t* a, uint64_t* b, uint64_t remainder);
uint64_t* bv_sdivrem(uint64_t* a, uint64_t* b, uint64_t remainder);
uint64_t* bv_ext(uint64_t* a, uint64_t extra, uint64_t is_signed);
uint64_t* bv_slice(uint64_t* a, uint64_t u, uint64_t l);
uint64_t* bv_concat(uint64_t* a, uint64_t* b);

void      init_arrays();
uint64_t  arr_new(uint64_t kind, uint64_t x, uint64_t y, uint64_t z, uint64_t iw, uint64_t ew);
uint64_t  arr_base(uint64_t* state_nid, uint64_t symbolic);
uint64_t  arr_write(uint64_t a, uint64_t* index, uint64_t* value);
uint64_t  arr_ite(uint64_t c, uint64_t a, uint64_t b);
uint64_t* arr_element(uint64_t a, uint64_t index);
uint64_t* arr_base_read(uint64_t a, uint64_t* index, uint64_t bit, uint64_t prefix);
uint64_t  memo_hash(uint64_t a, uint64_t* index);
void      memo_rehash();
uint64_t* arr_read(uint64_t a, uint64_t* index);
uint64_t  is_constant_write(uint64_t a);
void      written_put(uint64_t key);

// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t AIG_FALSE = 0;
uint64_t AIG_TRUE  = 1;

// the switches of the words, see bitr.md: what the bit blaster concludes
// from the structure of a model before any formula goes to the loop

uint64_t blast_folds   = 1; // switch fold: a constant is known to be one, and what follows from constants is not built
uint64_t blast_hashes  = 1; // switch hash: a conjunction that was built before is not built again
uint64_t blast_cancels = 1; // switch cancel: what an operation and its inverse do is nothing, in the proof of identity

uint64_t blast_asks    = 0; // switch ask: the loop is asked whether a word is a constant, and what follows from it is not built

uint64_t aig_zero = 0; // without fold: the literal of the input that stands for false, known to the loop only

uint64_t* ask_words   = (uint64_t*) 0; // words the loop was asked about
uint64_t* ask_answers = (uint64_t*) 0; // and what they are: a constant, or themselves

uint64_t ask_size = 0;

uint64_t words_asked    = 0;
uint64_t words_answered = 0; // words that the loop found to be constants
uint64_t AIG_INPUT = -1; // left child of an input node

uint64_t BV_SCRATCH_SIZE = 1048576; // in words
uint64_t BV_STORE_CHUNK  = 1048576; // in words

uint64_t ARR_BASE  = 1;
uint64_t ARR_WRITE = 2;
uint64_t ARR_ITE   = 3;

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t* aig_left  = (uint64_t*) 0; // left child of each node
uint64_t* aig_right = (uint64_t*) 0; // right child of each node

uint64_t aig_nodes    = 0;
uint64_t aig_capacity = 0;

// the run so far, which says how large the tables of the run will be: the
// words of each kind when the last step ended, and those that step added

uint64_t RUN_GATE     = 0;
uint64_t RUN_VARIABLE = 1;
uint64_t RUN_CLAUSE   = 2;
uint64_t RUN_LITERAL  = 3;
uint64_t RUN_KINDS    = 4;

uint64_t* run_words = (uint64_t*) 0;
uint64_t* run_added = (uint64_t*) 0;

uint64_t run_steps_left = 0; // the steps from there to the bound, 0 if tables double

uint64_t RUN_WORDS = 640000000; // a run of more words at the bound, about 5 GB, may not get there, and its tables double

// the words of all tables that have an entry per gate, with the hash table,
// per variable, and per clause, with its two watches; a literal is a word

uint64_t GATE_WORDS     = 11;
uint64_t VARIABLE_WORDS = 23;
uint64_t CLAUSE_WORDS   = 8;

uint64_t* aig_table      = (uint64_t*) 0; // structural hash table of and-nodes
uint64_t  aig_table_size = 0;

uint64_t aig_ands   = 0;
uint64_t aig_inputs = 0;

uint64_t* aig_mark = (uint64_t*) 0; // cone a node was last part of
uint64_t* aig_var  = (uint64_t*) 0; // its variable in that cone

uint64_t* aig_assumed = (uint64_t*) 0; // per node: 1 if assumed true on the current path, 2 if false

uint64_t* assumed_nodes = (uint64_t*) 0; // nodes assumed, in order
uint64_t  assumed_count = 0;
uint64_t  assumed_capacity = 0;

uint64_t deciding      = 0; // evaluating on a path: choices are decided by what the path assumes
uint64_t pending_split = 0; // first literal met that the path does not decide yet
uint64_t cofactoring   = 0; // building the cofactor of a literal by what the path assumes

uint64_t* cofactor_stamps = (uint64_t*) 0; // per node: the assumptions its cofactor was built for
uint64_t* cofactor_values = (uint64_t*) 0; // and that cofactor

uint64_t assumption_epoch = 1; // changes whenever what the path assumes changes

uint64_t UNDO_ADD = 1;
uint64_t UNDO_SUB = 2;
uint64_t UNDO_XOR = 3;

uint64_t* undo_results = (uint64_t*) 0; // results of additions, subtractions, exclusive ors,
uint64_t* undo_kinds   = (uint64_t*) 0; // their kind,
uint64_t* undo_lefts   = (uint64_t*) 0; // and their operands,
uint64_t* undo_rights  = (uint64_t*) 0; // so that the inverse operation finds the operand back

uint64_t undo_size  = 0;
uint64_t undo_count = 0;

uint64_t* bv_scratch     = (uint64_t*) 0;
uint64_t  bv_scratch_top = 0;

uint64_t* bv_store     = (uint64_t*) 0;
uint64_t  bv_store_top = 0;

uint64_t* bv_table      = (uint64_t*) 0;
uint64_t  bv_table_size = 0;
uint64_t  bv_count      = 0;
uint64_t  bv_words      = 0; // the words of the bit vectors there are

uint64_t bv_carry = 0; // carry out of the most recent addition

uint64_t* arr_kind = (uint64_t*) 0;
uint64_t* arr_x    = (uint64_t*) 0;
uint64_t* arr_y    = (uint64_t*) 0;
uint64_t* arr_z    = (uint64_t*) 0;
uint64_t* arr_iw   = (uint64_t*) 0; // index width
uint64_t* arr_ew   = (uint64_t*) 0; // element width

uint64_t arr_count    = 0;

// what a step of a path reads, for -loops: pairs of an array and an index,
// or of 0 and the nid of a bit-vector state

uint64_t logging_reads = 0; // the step at hand is logged

uint64_t* read_log = (uint64_t*) 0;

uint64_t READ_LOG = 512; // the most reads of a step that are logged

uint64_t number_of_reads = 0;

uint64_t read_first = 0; // the first read of the next value that is being evaluated

void log_read(uint64_t a, uint64_t index);
void forget_reads(uint64_t nid);
uint64_t arr_capacity = 0;

uint64_t* memo_array = (uint64_t*) 0; // reads done: array,
uint64_t* memo_index = (uint64_t*) 0; // index,
uint64_t* memo_value = (uint64_t*) 0; // and result

uint64_t memo_size  = 0;
uint64_t memo_count = 0;

uint64_t* skip_array = (uint64_t*) 0; // reads at a constant index gone back from: array,
uint64_t* skip_index = (uint64_t*) 0; // index,
uint64_t* skip_value = (uint64_t*) 0; // and the array they arrived at

uint64_t skip_size  = 0;
uint64_t skip_count = 0;

uint64_t* arr_below = (uint64_t*) 0; // per write: the first array below it that is not a write at a constant index
uint64_t* arr_constant = (uint64_t*) 0; // per write: whether its index is constant

uint64_t* written_keys  = (uint64_t*) 0; // the constant indices ever written, on any path
uint64_t  written_size  = 0;
uint64_t  written_count = 0;

// -----------------------------------------------------------------
// ----------------------------- COUNT -----------------------------
// -----------------------------------------------------------------

uint64_t* new_count(uint64_t value);

uint64_t count_mantissa(uint64_t* count);
uint64_t count_exponent(uint64_t* count);
uint64_t count_is_exact(uint64_t* count);

void count_normalize(uint64_t* count);
void count_add(uint64_t* count, uint64_t* addend);

uint64_t entropy_in_hundredths(uint64_t* count);

void print_count(uint64_t* count);
void print_entropy(uint64_t* count);

// a count is mantissa * 2^exponent, the mantissa odd or zero, so that
// open bits only add to the exponent; a count whose mantissa did not
// fit is not exact, and is then a lower bound
//
// +---+----------+
// | 0 | mantissa |
// | 1 | exponent |
// | 2 | exact    | 1 if the count is exact, 0 if it is a lower bound
// +---+----------+

uint64_t COUNT_SIZE = 3;

// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t ENTROPY_FRACTION_BITS = 16; // bits of the binary logarithm after the point

// -----------------------------------------------------------------
// ----------------------------- WORLDS ----------------------------
// -----------------------------------------------------------------

void declare_over(char* symbol, uint64_t index, uint64_t bits);
void declare_fixed(char* symbol, uint64_t index, uint64_t value);
void declare_zero(char* symbol);

uint64_t* state_of_declaration(char* symbol);
uint64_t  bits_of_state(uint64_t* state_nid);
uint64_t  elements_of_state(uint64_t* state_nid);

uint64_t has_next(uint64_t* state_nid);
void check_declarations();

uint64_t read_element(uint64_t* state_nid, uint64_t index);
void     write_element(uint64_t* state_nid, uint64_t index, uint64_t value);

void take_snapshot();
void set_world(uint64_t world);

// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t MAX_DECLARATIONS = 64;

uint64_t MAX_BITS_OVER = 24; // the reference enumerates up to 2^24 worlds

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t* over_symbols = (uint64_t*) 0; // states with bits counted over
uint64_t* over_states  = (uint64_t*) 0; // their lines
uint64_t* over_indices = (uint64_t*) 0; // the element, 0 for a bit vector
uint64_t* over_bits    = (uint64_t*) 0; // the number of its lowest bits counted over

uint64_t number_of_overs = 0;

uint64_t* fixed_symbols = (uint64_t*) 0; // states with an element fixed to a value
uint64_t* fixed_states  = (uint64_t*) 0;
uint64_t* fixed_indices = (uint64_t*) 0;
uint64_t* fixed_values  = (uint64_t*) 0;

uint64_t number_of_fixed = 0;

uint64_t* zero_symbols = (uint64_t*) 0; // states whose open bits are zero unless declared otherwise
uint64_t* zero_states  = (uint64_t*) 0;

uint64_t number_of_zeros = 0;

uint64_t bits_over = 0; // number of bits counted over

uint64_t* snapshot = (uint64_t*) 0; // per state: its value, or a copy of its array, before the first step

// -----------------------------------------------------------------
// --------------------------- REFERENCE ---------------------------
// -----------------------------------------------------------------

uint64_t property_index(uint64_t* line);

uint64_t run_world();

void print_world(uint64_t world, uint64_t outcome);

void reference();

// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t WORLD_BAD      = 1; // a bad state is reached
uint64_t WORLD_HALTED   = 2; // no state changes any more
uint64_t WORLD_OPEN     = 3; // the bound on steps is reached
uint64_t WORLD_EXCLUDED = 4; // a constraint is violated: not a world

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t printing_worlds = 0; // print the outcome of every world that is not halted

uint64_t* world_property = (uint64_t*) 0; // the property that ended the most recent world
uint64_t  world_steps    = 0;             // and the number of instructions executed

uint64_t* bad_counts = (uint64_t*) 0; // per property: number of worlds it ended
uint64_t* bad_firsts = (uint64_t*) 0; // the smallest number of instructions after which it did
uint64_t* bad_lasts  = (uint64_t*) 0; // and the largest

// -----------------------------------------------------------------
// ---------------------------- FORMULA ----------------------------
// -----------------------------------------------------------------

uint64_t formula_character();
void     skip_formula_blanks();
void     skip_formula_line();
uint64_t scan_formula_number();
void     formula_error(char* message);

void reset_formula(uint64_t variables);
void end_formula();

void load_formula(char* name);

uint64_t literal_variable(uint64_t literal);
uint64_t literal_is_negative(uint64_t literal);
uint64_t literal_value(uint64_t literal);

void print_literal(uint64_t fd, uint64_t literal);

void add_clause(uint64_t* literals, uint64_t size);

uint64_t negation(uint64_t literal);

void assign_literal(uint64_t literal);
void suppose_literal(uint64_t literal);
void imply_literal(uint64_t literal, uint64_t clause);
void unassign_to(uint64_t mark);

void formula_reference();

// a formula is a conjunction of clauses over variables 0 to n - 1; a
// literal is twice its variable, plus one if it is negative; a region is
// the values of the variables, on a trail in the order they were given;
// a literal on the trail is assumed, by a split, or implied by a clause,
// its reason, and its level is the number of literals assumed up to it;
// clauses that follow from the formula may be added behind its own

// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t VALUE_OPEN  = 0;
uint64_t VALUE_TRUE  = 1;
uint64_t VALUE_FALSE = 2;

uint64_t MAX_REFERENCE_VARIABLES = 24; // the reference enumerates up to 2^24 worlds

// ------------------------ GLOBAL VARIABLES -----------------------

char* formula_name = (char*) 0;

char*    formula_text = (char*) 0; // formula file in memory
uint64_t formula_size = 0;         // in bytes
uint64_t formula_pos  = 0;         // current character
uint64_t formula_line = 1;         // current line number

uint64_t number_of_variables   = 0;
uint64_t number_of_clauses     = 0; // clauses of the formula
uint64_t number_of_all_clauses = 0; // and with the clauses added

uint64_t* clause_starts   = (uint64_t*) 0; // per clause: its first literal, and one more for the end
uint64_t* clause_literals = (uint64_t*) 0;

uint64_t* clause_glues    = (uint64_t*) 0; // per clause added: the number of levels of its literals when it was learned
uint64_t* clause_deleted  = (uint64_t*) 0; // per clause added: 1 if it was forgotten again
uint64_t* clause_attached = (uint64_t*) 0; // per clause: 1 if its first two literals are watched

uint64_t clause_capacity   = 0; // clauses there is memory for
uint64_t literal_capacity  = 0; // literals there is memory for
uint64_t variable_capacity = 0; // variables there is memory for

uint64_t* literal_values   = (uint64_t*) 0; // per literal: open, true, or false; a variable has the value of its positive literal
uint64_t* variable_levels  = (uint64_t*) 0; // number of literals assumed when it got its value
uint64_t* variable_reasons = (uint64_t*) 0; // clause that implied its value, plus one, or 0
uint64_t* variable_phases  = (uint64_t*) 0; // the value it had last, or open if it never had one

uint64_t* trail       = (uint64_t*) 0; // literals made true, in order
uint64_t  trail_size  = 0;
uint64_t  trail_level = 0; // number of literals assumed on the trail
uint64_t  propagated  = 0; // literals on the trail whose watched clauses were looked at

// -----------------------------------------------------------------
// ----------------------------- LOOP ------------------------------
// -----------------------------------------------------------------

uint64_t* count_of_power(uint64_t exponent);

void      enter(uint64_t* ledger, uint64_t exponent);
uint64_t* count_of_regions(uint64_t* ledger, uint64_t largest);
uint64_t* count_of_ledger(uint64_t* ledger);
uint64_t  ledgers_account();

uint64_t open_variables();
uint64_t ledger_size();

void trace(char* event, uint64_t literal, uint64_t clause);

uint64_t is_answered();

void     enter_region();
void     leave_region();
uint64_t bracket_region();
uint64_t resume_region();
void     count_region();

void clear_ledger(uint64_t* ledger);

void     reset_loop();
uint64_t solve();

void print_model();
void print_interval(uint64_t* total);
void print_ledger();
void print_measure();

void loop();

// the loop of the story: bracket a region; if the bracket is undecided,
// split the region on the bit the estimate picks and bracket the halves

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t asking_whether = 0; // the question is whether the count is zero: stop at the first world found

// the measure of a run, in three numbers, see bitr.md: what every technique
// trades one of for another
//
// regions: the sets of worlds that were looked at as one, a path taking a
// step, a region of the loop being bracketed, a row of a truth table;
//
// work: what looking at them took, in characters read, bits of the lines
// of a model evaluated, gates built, clauses written and clauses looked
// at, and gates computed for a row, each as one; on mipster, a unit of
// work is some 1,000 instructions, see make map;
//
// kept: what was there to be looked up at the most, in words: the gates
// and the bit vectors of the model, the largest formula with what was
// learned and not forgotten, and the states of the paths alive.

uint64_t measure_regions = 0;
uint64_t measure_work    = 0;

uint64_t measure_clauses = 0; // the most words a formula had, with the learned clauses remembered

void measure_question();
void print_measures();

uint64_t found_regions = 0; // regions that are full so far

// the ledger: how many worlds each rule disposed of, as the number of
// regions of each size, so that no world is lost to rounding: a region
// with f open bits is entered as one region at exponent f

uint64_t* ledger_empty     = (uint64_t*) 0; // regions that violate a clause
uint64_t* ledger_full      = (uint64_t*) 0; // regions that satisfy all clauses
uint64_t* ledger_propagate = (uint64_t*) 0; // halves that unit propagation found empty
uint64_t* ledger_pure      = (uint64_t*) 0; // halves that pure literals make irrelevant
uint64_t* ledger_learn     = (uint64_t*) 0; // regions and halves that a learned clause found empty
uint64_t* ledger_open      = (uint64_t*) 0; // regions not looked at since the question was answered

// the measure: what the search cost

uint64_t undecided_regions = 0; // regions split
uint64_t empty_regions     = 0; // regions found empty
uint64_t brackets_taken    = 0; // regions bracketed
uint64_t clauses_visited   = 0; // clauses looked at by all brackets
uint64_t heap_steps        = 0; // steps up and down the heap that are not in measure_work yet

uint64_t restarting = 0; // the loop is on its way back to the region of all worlds
uint64_t restarts   = 0; // times it went back

uint64_t jumping      = 0; // the loop is on its way back to a region of a lower level
uint64_t jump_level   = 0; // the level of that region, at most
uint64_t jumps        = 0; // times it jumped
uint64_t region_depth = 0; // number of splits on the way to the region

uint64_t REGION_DONE  = 0; // the region is disposed of
uint64_t REGION_SPLIT = 1; // a half of it is on the trail and is next
uint64_t REGION_AGAIN = 2; // the region is next, again

// the open regions, a row per split on the way to the region at hand

uint64_t  region_capacity = 0;
uint64_t* region_marks    = (uint64_t*) 0; // size of the trail before the region was bracketed
uint64_t* region_splits   = (uint64_t*) 0; // and after
uint64_t* region_clauses  = (uint64_t*) 0; // the clauses it knows: what is learned from here on is new to it
uint64_t* region_literals = (uint64_t*) 0; // the literal supposed in its first half, and not in its second
uint64_t* region_halves   = (uint64_t*) 0; // which half is looked at, 1 or 2

uint64_t* model_values = (uint64_t*) 0; // per variable: its value in the first world found

uint64_t model_found = 0;

char*    trace_name = (char*) 0; // file to write the trace to
uint64_t trace_fd   = 0;

// -----------------------------------------------------------------
// ---------------------------- BRACKET ----------------------------
// -----------------------------------------------------------------

uint64_t scan_clauses();
uint64_t find_pure_literal();

void     imply_by(uint64_t literal, uint64_t clause);
uint64_t  watch_class(uint64_t capacity);
uint64_t* new_watches(uint64_t capacity);
void     attach(uint64_t literal, uint64_t clause);
uint64_t literal_rank(uint64_t literal);
uint64_t examine(uint64_t clause);
uint64_t propagate();
uint64_t is_full();

uint64_t bracket();

void learn(uint64_t conflict);
void give_back_literals(uint64_t clause);
void forget();

// the bracket of a region: empty, full, or undecided; a bracket that
// propagates makes the region smaller before it says undecided

// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t BRACKET_EMPTY     = 0; // lo = hi = 0
uint64_t BRACKET_FULL      = 1; // lo = hi = 2^(open variables)
uint64_t BRACKET_UNDECIDED = 2; // lo = 0, hi = 2^(open variables)
uint64_t BRACKET_UNIT      = 3; // a clause has one open literal and no true one

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t bracket_propagates = 1; // switch propagate: unit propagation
uint64_t bracket_pure       = 0; // switch pure: pure literals, only if asking whether; off unless asked for
uint64_t bracket_learns     = 1; // switch learn: a clause from every region found empty
uint64_t bracket_reduces    = 1; // switch reduce: learned clauses are forgotten again
uint64_t bracket_watches    = 1; // switch watch: look only at clauses of which a watched literal became false

uint64_t bracket_from = 0; // the first clause the region has not been bracketed with

uint64_t* watch_free = (uint64_t*) 0; // per size of a list: the lists of that size that were outgrown

uint64_t* watch_chunk = (uint64_t*) 0; // the memory that new lists are taken from

uint64_t watch_chunk_left = 0;
uint64_t watch_chunk_size = 1024;    // in words, twice as many each time
uint64_t WATCH_CHUNK      = 1048576; // until it has so many

uint64_t* watch_lists      = (uint64_t*) 0; // per literal: the clauses that watch it
uint64_t* watch_sizes      = (uint64_t*) 0;
uint64_t* watch_capacities = (uint64_t*) 0;

uint64_t* variable_seen = (uint64_t*) 0; // per variable: part of the clause being learned
uint64_t* seen_stack    = (uint64_t*) 0; // the variables seen, to forget them again
uint64_t* learned       = (uint64_t*) 0; // the clause being learned
uint64_t* level_zeros   = (uint64_t*) 0; // its literals false at level 0, with carry
uint64_t* learned_from  = (uint64_t*) 0; // the clauses it was resolved from: the conflict, then the reasons, last implied first

uint64_t learned_clauses  = 0; // clauses learned
uint64_t learned_literals = 0; // and their literals

uint64_t* level_stamps = (uint64_t*) 0; // per level: the learned clause it was last counted for

uint64_t remembered_clauses = 0; // learned clauses not forgotten
uint64_t peak_remembered    = 0; // and the most there were in a run

uint64_t remembered_words = 0; // the words of the learned clauses not forgotten, a word per literal and one per clause
uint64_t peak_words       = 0; // and the most there were in a run
uint64_t forgotten_clauses  = 0; // learned clauses forgotten
uint64_t reduce_limit       = 0; // learned clauses remembered before some are forgotten

uint64_t REDUCE_STEP = 300; // clauses that the limit grows by each time some are forgotten
uint64_t first_reduce_limit = 0; // and before the first are, 0 for the default

uint64_t bracket_clause  = 0; // the clause that makes the region empty, or is unit
uint64_t bracket_literal = 0; // the open literal of the unit clause

uint64_t* literal_occurs = (uint64_t*) 0; // per literal: whether it occurs in a clause not yet satisfied

// -----------------------------------------------------------------
// --------------------------- ESTIMATE ----------------------------
// -----------------------------------------------------------------

void bump(uint64_t variable);

uint64_t heap_before(uint64_t a, uint64_t b);
void     heap_place(uint64_t i, uint64_t variable);
void     heap_up(uint64_t i);
void     heap_down(uint64_t i);
void     heap_insert(uint64_t variable);
void     heap_open();
void     heap_pop();
void     heap_make();
void     heap_clear();
uint64_t is_reach_decided();

uint64_t estimate();

// the estimate of a region: the literal to make true first, for the
// variable to split on, and whether to give up the regions that are open
// and begin again with what was learned; it changes the cost and never
// the answer

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t estimate_branches = 1; // switch branch: split on the open variable that learned clauses name most,
                                // for the first clauses a question looks at, and in order after that: BRANCH_WORK
                                // if it counts, BRANCH_WORK_PER_CLAUSE for each clause of the formula if it asks whether

uint64_t BRANCH_WORK = 10000000; // it wins by much on some formulas and loses by much on others, see bitr-notebook.md

uint64_t BRANCH_WORK_PER_CLAUSE = 25000; // a question of model checking reaches 10 million in less than a second

uint64_t branch_budget = 0; // the clauses the question at hand may look at before it begins again in order

uint64_t branch_gave_up = 0; // the question at hand has looked at more clauses than that
uint64_t forgetting_all = 0; // and begins again with nothing learned
uint64_t estimate_phases   = 1; // switch phase: first the half with the value the variable had last
uint64_t estimate_restarts = 1; // switch restart: begin again after a number of empty regions, only if asking whether
uint64_t estimate_jumps    = 1; // switch jump: go back to where a learned clause implies a literal, only if asking whether

uint64_t* variable_activities = (uint64_t*) 0; // per variable: how much learned clauses name it, the recent ones more

uint64_t activity_increment = 1;

// the variables by activity, the most active first and among equal ones
// the first, so that the top is the variable the scan of all would give;
// an assigned variable stays in the heap until it is at the top

uint64_t* heap_variables = (uint64_t*) 0; // the heap, from 0 on
uint64_t* heap_positions = (uint64_t*) 0; // per variable: its position in the heap plus 1, 0 if not in it

uint64_t heap_size = 0;
uint64_t heap_made = 0; // whether the heap has been made for the formula at hand

uint64_t first_open = 0; // no variable below it is open

uint64_t empty_since_restart = 0;  // regions found empty since the loop began again
uint64_t restart_limit       = 512; // and how many of them make it begin again
uint64_t first_restart_limit = 512; // the first time

uint64_t estimate_reaches = 1; // switch reach: a question of frames decides only on the variables it reaches
uint64_t frames_compares  = 1; // conditions: an element of a cube may be a condition on the state

uint64_t reaching = 0; // the question at hand does

uint64_t* reach_marks     = (uint64_t*) 0; // per variable: the last question that reached it,
uint64_t  reach_mark      = 0;             // and the number of the one at hand
uint64_t* reach_variables = (uint64_t*) 0; // the variables that it reaches
uint64_t  reach_size      = 0;

uint64_t question_limit    = 0; // of the work of a question that may be given up, 0 if it may not
uint64_t question_gave_up  = 0; // the question was given up: that it found no world says nothing

// -----------------------------------------------------------------
// ------------------------------ CNF ------------------------------
// -----------------------------------------------------------------

uint64_t is_choice(uint64_t n);
uint64_t choice_clauses();
uint64_t add_to_cone(uint64_t top, uint64_t n);
uint64_t cnf_build(uint64_t root);
uint64_t cnf_add(uint64_t root);
uint64_t cnf_literal(uint64_t l);
void     add_gate(uint64_t v, uint64_t a, uint64_t b);
void     add_two(uint64_t a, uint64_t b);
void     add_three(uint64_t a, uint64_t b, uint64_t c);
void     add_choice(uint64_t v, uint64_t s, uint64_t t, uint64_t e);
void     cnf_solver(uint64_t root);
void     make_cone_values();

void      carry_extend(uint64_t variables);
uint64_t  carry_literal(uint64_t l);
uint64_t  variable_order(uint64_t variable);
uint64_t  variable_at(uint64_t order);
void      carry_unit(uint64_t literal);
void      carry_solver(uint64_t root);

uint64_t carrying = 2; // switch carry: the formula of the loop is one for the run, and what it learned is kept for the next question; 2 is on without fork, off with it

uint64_t* carry_var = (uint64_t*) 0; // per gate: its variable plus 1 in the formula of the run, 0 if it has none yet

uint64_t carry_var_capacity = 0;
uint64_t carry_var_gates    = 0; // the gates that have an entry
uint64_t carry_vars         = 0; // variables of the formula of the run
uint64_t carry_started      = 0; // whether there is a formula of the run
uint64_t carry_new          = 0; // the first clause the question at hand added
uint64_t carry_question     = 0; // the first of its units
uint64_t carry_learned      = 0; // the first clause it learned


uint64_t* carry_order = (uint64_t*) 0; // per variable: its place in the order, the question's cone first



uint64_t* carry_units      = (uint64_t*) 0; // the units learned, for every question
uint64_t  carry_unit_count = 0;

uint64_t CARRY_UNITS = 1048576;
void     cnf_print_literal(uint64_t fd, uint64_t l);
void     cnf_print_clause(uint64_t fd, uint64_t a, uint64_t b, uint64_t c);
void     cnf_print_choice(uint64_t fd, uint64_t v, uint64_t s, uint64_t t, uint64_t e);
void     cnf_dimacs(uint64_t root);

uint64_t aig_model(uint64_t l);
uint64_t table(uint64_t root, uint64_t first);
uint64_t ask_cone(uint64_t root);
uint64_t ask_in_turn(uint64_t root);
uint64_t aig_solve(uint64_t root);

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t* cone_nodes  = (uint64_t*) 0; // nodes of the current cone in post-order
uint64_t* cone_stack  = (uint64_t*) 0;
uint64_t* cone_values = (uint64_t*) 0; // value of each variable in the model

uint64_t cone_capacity = 0;
uint64_t cone_values_capacity = 0;
uint64_t cone_size     = 0;
uint64_t cone_id       = 0;

uint64_t* cnf_clause = (uint64_t*) 0;

uint64_t cnf_chooses = 1; // switch choice: a choice, s ? t : e, is one variable of the loop, and not three

uint64_t choice_s = 0; // the choice that is_choice found last, literals
uint64_t choice_t = 0;
uint64_t choice_e = 0;

uint64_t gate_clauses  = 0; // the clauses that say what gates are, of all questions
uint64_t gate_literals = 0; // and their literals

uint64_t model_is_trivial = 0;

uint64_t solving_by_loop = 1; // switch loop: a question about a formula goes to the loop; without it, to the truth
                              // table over the inputs of the formula, where all else is evaluated

uint64_t TABLE_INPUTS = 24; // inputs of a formula that a truth table is made for

uint64_t table_inputs = 0; // inputs of the formula of the most recent truth table
uint64_t table_rows   = 0; // rows of all truth tables

char*    dimacs_prefix = (char*) 0; // write each CNF as prefix-n.cnf
uint64_t dimacs_limit  = 0;         // if it has at most this many variables, 0 for no limit
uint64_t dimacs_files  = 0;

uint64_t sat_calls           = 0;
uint64_t sat_max_variables   = 0;
uint64_t sat_total_variables = 0;
uint64_t sat_total_clauses   = 0;
uint64_t sat_total_conflicts = 0;
uint64_t sat_total_decisions = 0;

// -----------------------------------------------------------------
// --------------------- BOUNDED MODEL CHECKER ---------------------
// -----------------------------------------------------------------

void     make_assumptions();
uint64_t assumed_value(uint64_t l);
uint64_t assume_literal(uint64_t l);
void     undo_assumptions(uint64_t mark);
uint64_t decide(uint64_t l);

uint64_t aig_cofactor(uint64_t l);

void      undo_record(uint64_t* result, uint64_t kind, uint64_t* a, uint64_t* b);
uint64_t  undo_find(uint64_t* result);
uint64_t* bv_add_normal(uint64_t* a, uint64_t* b);
uint64_t* bv_sub_normal(uint64_t* a, uint64_t* b);
uint64_t* bv_xor_normal(uint64_t* a, uint64_t* b);
uint64_t  bv_eq_normal(uint64_t* a, uint64_t* b);

uint64_t* arr_probe(uint64_t a, uint64_t* index);

uint64_t width_of(uint64_t* line);
uint64_t  ask_hash(uint64_t* a);
void      ask_remember(uint64_t* a, uint64_t* answer);
uint64_t* ask(uint64_t* a);

uint64_t sym_bit(uint64_t* line);
uint64_t state_value(uint64_t* line);
uint64_t sym_eval(uint64_t* line);
void     sym_init(uint64_t all_symbolic);

uint64_t bv_model(uint64_t* a);
uint64_t sym_element_model(uint64_t* state_nid, uint64_t index);
uint64_t sym_block_model(uint64_t limit);
void     write_witness();

void     sym_cases(uint64_t* line, uint64_t guard);
void     init_paths();
void     add_next_path(uint64_t guard, uint64_t* states, uint64_t steps, uint64_t* cases);

void      add_case(uint64_t* cases, uint64_t guard, uint64_t more);
void      add_cases(uint64_t* cases, uint64_t guard, uint64_t more, uint64_t* others);
uint64_t* join_cases(uint64_t g, uint64_t s, uint64_t* c, uint64_t h, uint64_t t, uint64_t* d);
uint64_t  frame_instructions();
uint64_t  control_value(uint64_t p);
void      set_controls();
uint64_t  path_waiting(uint64_t p);
void      print_goal(uint64_t p, uint64_t open, uint64_t* worlds);
void      check_lemma(uint64_t* line, uint64_t guard);

uint64_t  at_cut(uint64_t* states);
uint64_t  cut_writes(uint64_t* states, uint64_t* before, uint64_t adding);
uint64_t* cut_havoc(uint64_t* states);
void      cut_arrival(uint64_t p);
void      print_supposed();
void      check_kept(uint64_t* line, uint64_t guard);
void      print_cut();

uint64_t* new_history(uint64_t* parent, uint64_t* states, uint64_t steps);
void      print_written(uint64_t* states, uint64_t* before);
void      keep_reads(uint64_t first);
void      print_read(uint64_t* history, uint64_t* before);
void      report_loop(uint64_t p);
void      print_lemmas();
uint64_t  path_before_bound(uint64_t p);
uint64_t same_known_elements(uint64_t a, uint64_t b);
void     join_paths();
uint64_t check_bads(uint64_t guard);

uint64_t* declared_bits(uint64_t* state_nid, uint64_t index, uint64_t width);
uint64_t* count_formula(uint64_t root, uint64_t* ledger);
uint64_t  paths_account();
void      print_path_ledger();
void      print_path_count();

void     path_successors(uint64_t guard, uint64_t* states);
uint64_t path_step(uint64_t guard, uint64_t* states, uint64_t steps, uint64_t* cases);

void     any_start();
uint64_t any_step(uint64_t steps);
uint64_t prove_step(uint64_t steps);

uint64_t  frames_variable();
void      frames_level();
uint64_t  frames_apply();
void      frames_properties();
void      frames_word(uint64_t* line, uint64_t* initial);
void      find_input_words();
void      frames_model();
void      frames_cone();
void      frames_formula();
void      mark_clause(uint64_t clause);
void      explain_question();
void      explain_conflict(uint64_t clause);
uint64_t  is_fact_needed(uint64_t literal);
void      add_fact(uint64_t literal);
uint64_t  state_fact(uint64_t literal, uint64_t value);
uint64_t  suppose_fact(uint64_t literal);
uint64_t  suppose_facts();
void      skip_examined_clauses();
uint64_t  ask_facts();
uint64_t  has_literal(uint64_t clause, uint64_t literal);
void      end_question(uint64_t clause);
uint64_t  node_value(uint64_t literal);
uint64_t  push_children(uint64_t top, uint64_t n);
uint64_t* explain_state(uint64_t* target);
uint64_t* new_way(uint64_t* rest);
uint64_t  is_not_initial(uint64_t element);
uint64_t  has_initial_state(uint64_t* cube);
void      add_level_facts(uint64_t level);
void      add_cube_clause(uint64_t literal, uint64_t* cube);
uint64_t  impossible_element(uint64_t* cube);
uint64_t  is_element_needed(uint64_t element);
void      needed_elements(uint64_t* cube, uint64_t impossible);
uint64_t  is_reached_from(uint64_t level, uint64_t* cube);
void      stamp_cube(uint64_t* cube);
uint64_t  stamped_elements(uint64_t* cube);
void      add_lemma_clause(uint64_t lemma);
void      forget_lemmas(uint64_t* cube, uint64_t level);
void      reach_lemma(uint64_t* cube);
void      add_lemma(uint64_t* cube, uint64_t level);
uint64_t  is_excluded(uint64_t* cube, uint64_t level);
void      copy_without(uint64_t* cube, uint64_t element);
uint64_t  keep_needed(uint64_t* cube, uint64_t tried);
void      generalize(uint64_t* cube, uint64_t level);
void      oblige(uint64_t* cube, uint64_t level, uint64_t* way);
uint64_t  exclude_cube(uint64_t* cube, uint64_t level, uint64_t* way);
uint64_t  meet_obligations();
uint64_t  is_bad_in(uint64_t level);
uint64_t  raise_lemmas(uint64_t level);
uint64_t  is_closed();
uint64_t  write_cube(uint64_t fd, uint64_t nid, uint64_t sid, uint64_t* cube);
uint64_t  write_proof();
void      end_frames();
uint64_t  frames_find();
void      resume_frames();
uint64_t  suppose_inputs(uint64_t* way, uint64_t* marks, uint64_t guard);
uint64_t  suppose_first_cube();
void      go_first_way();
uint64_t  conclude_frames(uint64_t found);
uint64_t  prove_frames();
void      frames_turn();
void      prove_again();

uint64_t bmc();
void     print_bmc_statistics();

void     frame_states(uint64_t* states, uint64_t steps);
void     keep_states(uint64_t* successor, uint64_t* states);

void     save_model(uint64_t* model);
void     restore_model(uint64_t* model);
void     assume(uint64_t l);
void     sym_assume_frame();
uint64_t aig_evaluate(uint64_t l);
uint64_t bv_evaluate(uint64_t* a);
uint64_t solve_on_path(uint64_t goal);
void     check_state_at(uint64_t* line, uint64_t* index);
void     sym_step_frame();
uint64_t evaluate_path();
void     check_state(uint64_t* line);
void     check_path();
void     prove_paths();
uint64_t prove_identity();


// ------------------------ GLOBAL CONSTANTS -----------------------

uint64_t MAX_CASES = 64; // constants a bit-vector state may choose between when forking

uint64_t WAIT_STEPS = 64; // instructions that a path may be ahead of a path that waits for it

uint64_t JOIN_INDEX_BITS = 5; // bits of the index of an array state whose elements are compared before paths are joined

// ------------------------ GLOBAL VARIABLES -----------------------

uint64_t* uninitialized_states = (uint64_t*) 0; // per nid: state without init and not loaded

uint64_t* state_slots = (uint64_t*) 0; // per state nid: its slot in the states of a path
uint64_t* slot_nids   = (uint64_t*) 0; // per slot: its state nid

uint64_t number_of_slots = 0;

uint64_t* path_guards = (uint64_t*) 0; // per path: literal that is true on the path
uint64_t* path_states = (uint64_t*) 0; // per path: value of each state
uint64_t* next_guards = (uint64_t*) 0; // the same for the paths of the next frame
uint64_t* next_states = (uint64_t*) 0;

uint64_t* path_steps = (uint64_t*) 0; // per path: instructions executed on it
uint64_t* path_cases = (uint64_t*) 0; // per path: 0, or where it was joined from paths with different numbers of
uint64_t* next_steps = (uint64_t*) 0; // instructions executed, the number of cases, and per case a literal that
uint64_t* next_cases = (uint64_t*) 0; // is true in its worlds and the instructions executed more in them

uint64_t* next_waited = (uint64_t*) 0; // per path of the next frame: it waited in this round

uint64_t* path_controls = (uint64_t*) 0; // per path: where it is, the value of the first state that forked

uint64_t path_waits = 0; // switch wait, a rule of the estimate: a path waits for the paths behind it
uint64_t waiting    = 0; // the path that is added to the next frame waited

uint64_t path_proves  = 0; // switch prove, off by default: induction over steps, asked next to the paths
uint64_t proving_work = 0; // of the questions from any state so far

uint64_t PROVE_WORK = 300000000; // and how much of it a run spends on them in all, see bitr-notebook.md

uint64_t proven_steps = 0; // the number of good steps after which no bad state is reached from any state, 0 if not known

uint64_t  good_guard  = 0;             // the runs from any state: true in the worlds in which all steps were good
uint64_t* good_states = (uint64_t*) 0; // and the state after them, per slot

uint64_t path_frames = 0; // switch frames, off by default: lemmas by the number of steps, before the paths take one

uint64_t FRAMES_WORK = 600000000; // and how much work a run spends on them in all, or in the first turn, see bitr-notebook.md

uint64_t path_again = 0; // switch again, off by default: frames and the bounded check take turns, see frames_turn

uint64_t frames_budget  = 0; // the work of the turn of frames at hand
uint64_t frames_unbound = 0; // frames goes on with no budget and no bound, as nothing waits for it
uint64_t frames_resumed = 0; // it goes on at the level where it was
uint64_t frames_waiting = 0; // it waits for its next turn
uint64_t frames_decided = 0; // the run is at an end by what it found in its turn

uint64_t bounded_budget = 0; // the work of the turn of the bounded check at hand
uint64_t bounded_work   = 0; // and the work of the run before it

uint64_t* first_states = (uint64_t*) 0; // the initial state, per slot

uint64_t frames_work    = 0; // the work of the run before the first question of the turn
uint64_t frames_gave_up = 0; // the budget is used up

char* proof_name = (char*) 0; // -proof: the file that the lemmas of a proof are written to

uint64_t frames_bad = 0; // of any state: is it bad, and its constraints, as literals

uint64_t* frames_constraints = (uint64_t*) 0;

uint64_t number_of_frames_constraints = 0;

uint64_t number_of_state_bits = 0;

uint64_t* bit_literals = (uint64_t*) 0; // per bit of the state: the input that it is,
uint64_t* bit_nexts    = (uint64_t*) 0; // its value after a step, a literal,
uint64_t* bit_initials = (uint64_t*) 0; // its initial value, 2 if it is open,
uint64_t* bit_nids     = (uint64_t*) 0; // its state in the model
uint64_t* bit_places   = (uint64_t*) 0; // and its place there, from the lowest bit on, and
uint64_t* bit_reached  = (uint64_t*) 0; // whether a bad state or a constraint depends on it
uint64_t* node_bits    = (uint64_t*) 0; // per node: the element that it is, plus one

// with conditions an element is a bit of the state or a condition on the state. The tables above have the
// conditions after the bits: the literal of a condition is a gate, its nid is that of a comparison of the
// model, with 0 for the place, or of the first of two words that may be equal, with the nid of the second

uint64_t number_of_elements = 0;

uint64_t* kinds = (uint64_t*) 0; // per nid: a word of the same kind, itself if there is no other to go to

uint64_t* candidate_literals = (uint64_t*) 0; // per comparison that may be a condition: its gate,
uint64_t* candidate_nids     = (uint64_t*) 0; // and what the condition will have for its nid
uint64_t* candidate_places   = (uint64_t*) 0; // and for its place

uint64_t number_of_candidates = 0;

uint64_t  condition_nodes = 0;             // nodes when the comparisons were built, for the tables per node:
uint64_t* gate_marks      = (uint64_t*) 0; // is it below a comparison,
uint64_t* gate_nexts      = (uint64_t*) 0; // its value after a step, a literal, plus one, 0 if it depends on more than the state,
uint64_t* gate_initials   = (uint64_t*) 0; // its initial value, 2 if it is not known,
uint64_t* gate_elements   = (uint64_t*) 0; // is it a condition already,
uint64_t* fan_firsts      = (uint64_t*) 0; // and where in the next table the gates are that it is a child of
uint64_t* fan_gates       = (uint64_t*) 0;

uint64_t* known_stamps = (uint64_t*) 0; // per node: the last cube that implied a value of it,
uint64_t* known_values = (uint64_t*) 0; // the value,
uint64_t* known_nodes  = (uint64_t*) 0; // and the nodes of which the cube at hand implies one
uint64_t  known_top    = 0;
uint64_t  known_stamp  = 0;

uint64_t* found_conditions = (uint64_t*) 0; // elements that the cube at hand implies
uint64_t* asked_cube       = (uint64_t*) 0; // those elements of a cube that a question is about

uint64_t frames_levels   = 0; // levels so far
uint64_t frames_capacity = 0;
uint64_t proven_level    = 0; // the level whose set is that of the level above

uint64_t* frames_literals    = (uint64_t*) 0; // per level: true if its lemmas hold
uint64_t* frames_obligations = (uint64_t*) 0; // per level: a list of cubes to exclude, each with the next, the cube, and its way to a bad state
uint64_t* free_obligations   = (uint64_t*) 0; // met, to be used again

uint64_t* input_words = (uint64_t*) 0; // per nid: the bits of an input in the one step of frames, 0 if none is read

uint64_t* found_inputs = (uint64_t*) 0; // literals of these bits, true in the world found, by which its state is explained

uint64_t number_of_found_inputs = 0;

uint64_t* first_cube = (uint64_t*) 0; // a cube with an initial state,
uint64_t* first_way  = (uint64_t*) 0; // and its way to a bad state

uint64_t* lemma_cubes   = (uint64_t*) 0; // per lemma: the cube that it excludes,
uint64_t* lemma_levels  = (uint64_t*) 0; // the level up to which it does,
uint64_t* lemma_clauses = (uint64_t*) 0; // and its clause in the formula

uint64_t frames_lemmas    = 0; // how many there are
uint64_t lemma_capacity   = 0;
uint64_t lemma_words      = 0; // of all lemmas there ever were

uint64_t* question_facts = (uint64_t*) 0; // the literals that are true in the worlds asked for

uint64_t number_of_facts = 0;
uint64_t fact_capacity   = 0;
uint64_t asking_facts    = 0; // the question at hand is one of facts

uint64_t* question_marks = (uint64_t*) 0; // per variable: the last question with the answer no that needed it

uint64_t question_mark      = 0; // the number of that question
uint64_t question_explained = 0; // whether it is known what the answer no to the question at hand needed

uint64_t question_literal = 0; // true in a question that has a clause of its own, which is
uint64_t* question_clause = (uint64_t*) 0;

uint64_t* element_stamps = (uint64_t*) 0; // per element and per node: the last cube or
uint64_t* node_stamps    = (uint64_t*) 0; // explanation that it was in
uint64_t frames_stamp    = 0;             // and the number of the one at hand

uint64_t* node_stack = (uint64_t*) 0; // nodes to be explained
uint64_t* found_bits = (uint64_t*) 0; // bits that explain them

uint64_t* reach_stamps = (uint64_t*) 0; // per node: the last question that reached it
uint64_t* reach_nodes  = (uint64_t*) 0; // the nodes that the question at hand reaches,
uint64_t  reach_top    = 0;             // and how many there are so far

uint64_t* lemma_bits     = (uint64_t*) 0; // the bits that lemmas are about,
uint64_t* bit_is_lemma   = (uint64_t*) 0; // per bit: is it one of them,
uint64_t  number_of_lemma_bits = 0;       // and how many there are

uint64_t* smaller_cube = (uint64_t*) 0; // a cube with one element less
uint64_t* needed_cube  = (uint64_t*) 0; // what was needed of a cube that is not reached

uint64_t cube_nid = 0; // the last line written about a cube

uint64_t control_known = 0; // a state has forked
uint64_t control_slot  = 0; // the slot of the first state that forked: where a path is

uint64_t reporting_goals = 0; // -goals: the paths at the bound are goals, and each is printed with one of its worlds
uint64_t number_of_goals = 0;

char* world_label = (char*) 0; // what a world that is printed is: a witness, or a world of a goal

uint64_t checking_lemmas = 0; // -lemmas: a constraint is a lemma, and a world that violates it is reported

uint64_t* lemma_violated = (uint64_t*) 0; // per nid of a constraint: a world was found that violates it

uint64_t number_of_lemmas   = 0; // constraints looked at
uint64_t violated_lemmas    = 0; // of which violated

uint64_t stopped_at_first = 0; // the run stopped at a bad state, with paths that were not looked at

// -cut state value: where the state has the value, the head of a loop, a
// path goes on from any state that the lemmas allow, see bitr.md. A path
// that comes there once more is at an end if the lemmas hold again: by
// induction, they hold whenever the loop is at its head.

char*    cut_name  = (char*) 0; // the state, by its name: the program counter
uint64_t cut_value = 0;         // and its value at the head of the loop
uint64_t cut_slot  = 0;

uint64_t CUT_BEFORE  = 0; // no path has come to the cut
uint64_t CUT_ONCE    = 1; // a path has: its state is kept, to see what a pass writes
uint64_t CUT_SUPPOSE = 2; // a path has again: the words written are any words that the lemmas allow
uint64_t CUT_FAILED  = 3; // what a pass writes cannot be said

uint64_t cut_phase = 0;

uint64_t CUT_BASE  = 1; // in this step the lemmas are checked, whatever -lemmas says
uint64_t CUT_ANY   = 2; // in this step the lemmas are supposed
uint64_t CUT_AGAIN = 3; // in this step the lemmas are checked, and the path is at an end
uint64_t CUT_CHECK = 4; // in this step the lemmas are checked and nothing else is done

uint64_t cut_step = 0; // what the step at hand is, 0 if no path is at the cut

uint64_t* cut_states = (uint64_t*) 0; // the state in which a path first came to the cut
uint64_t* any_states = (uint64_t*) 0; // the state from which a pass is made with the lemmas supposed

uint64_t* cut_slots   = (uint64_t*) 0; // the words that a pass writes: the slot of the state,
uint64_t* cut_indices = (uint64_t*) 0; // the index if it is an array state,
uint64_t* cut_words   = (uint64_t*) 0; // and the word that stands for any value of it

uint64_t CUT_WORDS = 1024; // the most words that a pass may write

uint64_t number_of_cut_words = 0;

uint64_t cut_not_kept = 0; // a lemma does not hold again after a pass
uint64_t cut_possible = 0; // a bad state is reached from a state that the lemmas allow
uint64_t cut_passes   = 0; // paths that came to the cut again with the lemmas supposed

uint64_t cut_next_paths = 0; // the paths of the next frame before the path at hand took its step

// there may be more than one cut, for loops in loops: the cut at hand is
// in the variables above, and all of them are in these tables. A path
// that comes to any cut with the lemmas supposed is at an end, so the
// words of a cut are all words in which two states at it differ, whatever
// loop wrote them: a path that comes to a cut with a word that is not one
// of them goes on from there with that word any word as well.

uint64_t MAX_CUTS = 16;

uint64_t number_of_cuts = 0;
uint64_t current_cut    = 0;

uint64_t* cuts_value   = (uint64_t*) 0;
uint64_t* cuts_phase   = (uint64_t*) 0;
uint64_t* cuts_states  = (uint64_t*) 0;
uint64_t* cuts_any     = (uint64_t*) 0;
uint64_t* cuts_slots   = (uint64_t*) 0;
uint64_t* cuts_indices = (uint64_t*) 0;
uint64_t* cuts_words   = (uint64_t*) 0;
uint64_t* cuts_count   = (uint64_t*) 0;
uint64_t* cuts_passes  = (uint64_t*) 0;

uint64_t cut_origin   = 0; // the cut, plus one, from which the paths at hand go on with the lemmas supposed, or 0
uint64_t cut_base_at  = 0; // the value of the cut at which a lemma did not hold on a state that a run reaches
uint64_t cut_kept_at  = 0; // the value of the cut at which a lemma was not kept
uint64_t cut_from     = 0; // the value of the cut from whose states a bad state is reached

void     add_cut(uint64_t value);
void     select_cut(uint64_t c);
void     store_cut();

// -loops state: where a path is, by the value of the state, the program
// counter, at a value at which it was before, it is said so once, with the
// words that it wrote since: where a loop is, and what a pass writes, for
// whoever is to say a lemma. A path has a history for it, a list of where
// it was: the history before, the value, the state, the instructions, and
// whether it was at the value before.

char*    loops_name = (char*) 0; // the state, by its name
uint64_t loops_slot = 0;

uint64_t* path_histories = (uint64_t*) 0; // per path: its history
uint64_t* next_histories = (uint64_t*) 0; // the same for the paths of the next frame

uint64_t* frame_history = (uint64_t*) 0; // of the path that takes a step

uint64_t* loops_said  = (uint64_t*) 0; // the values that were said
uint64_t* loops_twice = (uint64_t*) 0; // per value said: a second pass was said as well

uint64_t LOOPS = 256; // the most values that are said

uint64_t number_of_loops = 0;

uint64_t  frame_steps = 0;             // steps and cases of the path of the current frame
uint64_t* frame_cases = (uint64_t*) 0;

uint64_t joined_steps = 0; // steps of the path most recently joined

uint64_t bound_paths = 0; // paths that reached the bound
uint64_t last_step   = 0; // the most instructions executed on a path before its last frame

uint64_t path_capacity        = 0;
uint64_t number_of_paths      = 0;
uint64_t number_of_next_paths = 0;

uint64_t* case_guards = (uint64_t*) 0; // cases of the most recent decomposition
uint64_t* case_values = (uint64_t*) 0;

uint64_t number_of_cases = 0;
uint64_t cases_constant  = 0;
uint64_t cases_visited   = 0;

uint64_t* fork_slots  = (uint64_t*) 0; // forking states of a frame and their cases
uint64_t* fork_firsts = (uint64_t*) 0;
uint64_t* fork_counts = (uint64_t*) 0;
uint64_t* fork_guards = (uint64_t*) 0;
uint64_t* fork_values = (uint64_t*) 0;

uint64_t blocked = 1; // literal that excludes all witnesses found so far

// counting: how many worlds reach a bad state, over the bits declared

uint64_t counting_paths = 0; // count the worlds that reach a bad state instead of listing them

uint64_t* path_found = (uint64_t*) 0; // worlds that reach a bad state, on all paths so far
uint64_t* path_open  = (uint64_t*) 0; // worlds on paths that reached the bound

// the ledger of paths: where every world went, as the number of regions of
// each size, as in the ledger of the loop, from which the regions come

uint64_t keeping_ledger = 0; // with the count: enter the worlds that reach no bad state as well, and check that none is lost

uint64_t* paths_bad         = (uint64_t*) 0; // worlds that reach a bad state
uint64_t* paths_halted      = (uint64_t*) 0; // worlds in which the machine halts and no bad state is reached
uint64_t* paths_constrained = (uint64_t*) 0; // worlds that violate a constraint before they reach a bad state
uint64_t* paths_open        = (uint64_t*) 0; // worlds on paths that reached the bound

uint64_t bad_any = 0; // literal that is true iff some bad state holds in the current frame

uint64_t path_forks = 1; // switch fork: a path is split where the next value of a state is a choice between constants;
                         // without it there is one path, and the model is unrolled

uint64_t path_cones = 1; // switch cone: a state that no bad state and no constraint depends on is not stepped

uint64_t path_joins = 1; // switch join, a rule of the bracket: paths that differ only in data are one path

uint64_t* open_slots = (uint64_t*) 0; // per slot: the state has no next, so it is open again in every step

uint64_t forked_paths = 0;
uint64_t joined_paths = 0;
uint64_t halted_paths = 0;
uint64_t max_paths    = 1;

uint64_t* sym_values = (uint64_t*) 0; // per nid: value in the frame of its stamp
uint64_t* sym_stamps = (uint64_t*) 0;
uint64_t* sym_states = (uint64_t*) 0; // per state nid: current value
uint64_t* sym_nexts  = (uint64_t*) 0; // per next nid: next value
uint64_t* sym_bases  = (uint64_t*) 0; // per state nid: initial value
uint64_t* sym_free   = (uint64_t*) 0; // per state nid: initial value is free
uint64_t* bad_lits   = (uint64_t*) 0; // per bad nid: literal in the current frame

uint64_t sym_frame = 0;

uint64_t checking_bmc  = 0; // bounded model checking instead of simulating
uint64_t verbose       = 0; // report progress per frame
uint64_t stop_at_first = 1; // stop at the first bad state found

uint64_t PATH_INFEASIBLE = 0;
uint64_t PATH_SPLIT      = 1;
uint64_t PATH_COMPLETE   = 2;

uint64_t* state_map          = (uint64_t*) 0; // state of the first model per state of the second
uint64_t* difference_indices = (uint64_t*) 0; // per array state: the free index at which it is compared
uint64_t* solved_paths       = (uint64_t*) 0; // per state: paths on which the solver had to prove it
uint64_t* failed_paths       = (uint64_t*) 0; // per state: paths on which it is not restored

uint64_t complete_paths   = 0;
uint64_t infeasible_paths = 0;
uint64_t solver_conflicts = 0;
uint64_t counterexamples  = 0;

char* second_model_name = (char*) 0; // model that undoes the first, for proving identity

uint64_t* assumptions = (uint64_t*) 0; // literals assumed: constraints, and bad states negated

uint64_t number_of_assumptions = 0;
uint64_t assumption_capacity   = 0;

uint64_t* eval_marks  = (uint64_t*) 0; // per node: evaluation it was last part of
uint64_t* eval_values = (uint64_t*) 0; // and its value then
uint64_t* eval_stack  = (uint64_t*) 0;

uint64_t eval_capacity = 0;
uint64_t eval_id       = 0;

uint64_t* first_model  = (uint64_t*) 0; // parser and symbolic tables of the first model
uint64_t* second_model = (uint64_t*) 0; // and of the second

char*    witness_file = (char*) 0; // file to write the input of a bad state to

uint64_t witnesses    = 0;


// -----------------------------------------------------------------
// ----------------------------- MAIN ------------------------------
// -----------------------------------------------------------------

uint64_t set_switch(char* name, uint64_t value);

uint64_t bitr_formula(uint64_t whether);

uint64_t bitr();

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ---------------------------- PARSER -----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t* read_whole_file(char* name) {
  uint64_t fd;
  uint64_t* buffer;
  uint64_t capacity;
  uint64_t* bigger;
  uint64_t bytes;

  // reads the file into a word-aligned buffer, model_size is its length in bytes

  fd = open_read_only(name);

  if (signed_less_than(fd, 0)) {
    printf("%s: could not open %s\n", selfie_name, name);

    exit(EXITCODE_IOERROR);
  }

  capacity = READ_CHUNK;
  buffer   = touch(zmalloc(capacity + READ_CHUNK), capacity + READ_CHUNK);

  model_size = 0;

  // mipster only reads into mapped memory at word-aligned addresses, so
  // the buffer is touched, and a short read is the end of the file

  bytes = READ_CHUNK;

  while (bytes == READ_CHUNK) {
    bytes = sign_extend(read(fd, (uint64_t*) ((uint64_t) buffer + model_size), READ_CHUNK), SYSCALL_BITWIDTH);

    if (signed_less_than(0, bytes)) {
      model_size = model_size + bytes;

      characters_read = characters_read + bytes;

      if (model_size + READ_CHUNK > capacity) {
        bigger = touch(zmalloc(2 * capacity + READ_CHUNK), 2 * capacity + READ_CHUNK);

        memcopy(bigger, buffer, round_up(model_size, sizeof(uint64_t)));

        buffer   = bigger;
        capacity = 2 * capacity;
      }
    }
  }

  return buffer;
}

uint64_t model_character() {
  if (model_pos < model_size)
    return load_character(model_text, model_pos);
  else
    return 0;
}

void next_model_character() {
  if (model_character() == 10)
    model_line = model_line + 1;

  model_pos = model_pos + 1;
}

void skip_blanks() {
  while (model_pos < model_size) {
    if (model_character() == 32)
      next_model_character();
    else if (model_character() == 9)
      next_model_character();
    else if (model_character() == 13)
      next_model_character();
    else
      return;
  }
}

uint64_t at_end_of_line() {
  if (model_pos >= model_size)
    return 1;
  else
    return model_character() == 10;
}

void skip_line() {
  while (not(at_end_of_line()))
    next_model_character();

  if (model_pos < model_size)
    next_model_character();
}

char* scan_token() {
  uint64_t start;
  uint64_t scanning;
  uint64_t c;
  uint64_t length;
  char* token;
  uint64_t i;

  // the next blank-separated token on the current line, or 0

  skip_blanks();

  start = model_pos;

  scanning = not(at_end_of_line());

  while (scanning) {
    c = model_character();

    if (c == 32)
      scanning = 0;
    else if (c == 9)
      scanning = 0;
    else if (c == 13)
      scanning = 0;
    else if (c == 59)
      // semicolon starts a comment
      scanning = 0;
    else {
      next_model_character();

      scanning = not(at_end_of_line());
    }
  }

  length = model_pos - start;

  if (length == 0)
    return (char*) 0;

  token = (char*) zmalloc(round_up(length + 1, sizeof(uint64_t)));

  i = 0;

  while (i < length) {
    store_character(token, i, load_character(model_text, start + i));

    i = i + 1;
  }

  return token;
}

char* scan_comment() {
  uint64_t start;
  uint64_t length;
  char* comment;
  uint64_t i;

  // the rest of the line after a semicolon, or 0

  skip_blanks();

  if (at_end_of_line())
    return (char*) 0;

  if (model_character() != 59) {
    // a symbol that names the line, which bitr does not keep
    scan_token();

    skip_blanks();

    if (at_end_of_line())
      return (char*) 0;
  }

  if (model_character() != 59)
    parse_error("comment expected");

  next_model_character();

  skip_blanks();

  start = model_pos;

  while (not(at_end_of_line()))
    next_model_character();

  length = model_pos - start;

  comment = (char*) zmalloc(round_up(length + 1, sizeof(uint64_t)));

  i = 0;

  while (i < length) {
    store_character(comment, i, load_character(model_text, start + i));

    i = i + 1;
  }

  return comment;
}

uint64_t parse_decimal(char* token) {
  uint64_t negative;
  uint64_t value;
  uint64_t i;
  uint64_t c;

  negative = 0;
  value    = 0;
  i        = 0;

  if (load_character(token, 0) == 45) {
    negative = 1;

    i = 1;
  }

  c = load_character(token, i);

  if (c == 0)
    parse_error("decimal number expected");

  while (c != 0) {
    if (c < 48)
      parse_error("decimal digit expected");
    else if (c > 57)
      parse_error("decimal digit expected");

    value = value * 10 + (c - 48);

    i = i + 1;

    c = load_character(token, i);
  }

  if (negative)
    return -value;
  else
    return value;
}

uint64_t parse_hexadecimal(char* token) {
  uint64_t value;
  uint64_t i;
  uint64_t c;

  value = 0;
  i     = 0;

  c = load_character(token, 0);

  if (c == 0)
    parse_error("hexadecimal number expected");

  while (c != 0) {
    if (c >= 48)
      if (c <= 57)
        value = value * 16 + (c - 48);
      else if (c >= 65)
        if (c <= 70)
          value = value * 16 + (c - 55);
        else if (c >= 97)
          if (c <= 102)
            value = value * 16 + (c - 87);
          else
            parse_error("hexadecimal digit expected");
        else
          parse_error("hexadecimal digit expected");
      else
        parse_error("hexadecimal digit expected");
    else
      parse_error("hexadecimal digit expected");

    i = i + 1;

    c = load_character(token, i);
  }

  return value;
}

uint64_t parse_binary(char* token) {
  uint64_t value;
  uint64_t i;
  uint64_t c;

  value = 0;
  i     = 0;

  c = load_character(token, 0);

  if (c == 0)
    parse_error("binary number expected");

  while (c != 0) {
    if (c == 48)
      value = value * 2;
    else if (c == 49)
      value = value * 2 + 1;
    else
      parse_error("binary digit expected");

    i = i + 1;

    c = load_character(token, i);
  }

  return value;
}

uint64_t* line_of_nid(uint64_t nid) {
  if (nid < nid_limit)
    if (nid > 0)
      return (uint64_t*) *(nid_lines + nid);

  return UNUSED;
}

void set_line_of_nid(uint64_t nid, uint64_t* line) {
  uint64_t* bigger;
  uint64_t  bigger_limit;

  if (nid == 0)
    parse_error("nid must be positive");

  if (nid >= nid_limit) {
    bigger_limit = nid_limit;

    if (bigger_limit == 0)
      bigger_limit = 1024;

    while (bigger_limit <= nid)
      bigger_limit = bigger_limit * 2;

    bigger = zmalloc(bigger_limit * sizeof(uint64_t*));

    if (nid_limit > 0)
      memcopy(bigger, nid_lines, nid_limit * sizeof(uint64_t*));

    nid_lines = bigger;

    bigger = zmalloc(bigger_limit * sizeof(uint64_t*));

    if (nid_limit > 0)
      memcopy(bigger, init_lines, nid_limit * sizeof(uint64_t*));

    init_lines = bigger;

    nid_limit = bigger_limit;
  }

  if (*(nid_lines + nid) != 0)
    parse_error("nid defined twice");

  *(nid_lines + nid) = (uint64_t) line;

  if (nid > max_nid)
    max_nid = nid;
}

uint64_t sort_bits(uint64_t* sid) {
  // the bits of a bit vector of this sort, 0 for an array

  if (sid != UNUSED)
    if (is_bitvector(sid))
      return (uint64_t) get_arg2(sid);

  return 0;
}

uint64_t is_wide(uint64_t* line) {
  return sort_bits(get_sid(line)) > SIZEOFUINT64INBITS;
}

uint64_t number_of_words(uint64_t bits) {
  return (bits + SIZEOFUINT64INBITS - 1) / SIZEOFUINT64INBITS;
}

uint64_t bits_of_word(uint64_t bits, uint64_t i) {
  // the bits of the i-th word of a word of so many bits: the last has the rest

  if (bits - i * SIZEOFUINT64INBITS > SIZEOFUINT64INBITS)
    return SIZEOFUINT64INBITS;
  else
    return bits - i * SIZEOFUINT64INBITS;
}

uint64_t* sid_of_bits(uint64_t bits) {
  // the first sort of the model of so many bits, at most 64, or a new one

  if (*(word_sids + bits) == 0)
    *(word_sids + bits) = (uint64_t) new_bitvec(bits, "bits of a wide word");

  return (uint64_t*) *(word_sids + bits);
}

uint64_t* new_words(uint64_t* sid) {
  return smalloc(number_of_words(sort_bits(sid)) * sizeof(uint64_t*));
}

uint64_t* line_of_words(uint64_t* sid, uint64_t* words) {
  uint64_t* line;

  // a word of more than 64 bits is a list of words, the lowest first. Its line
  // has the list and is no line of the model: only the parser sees it

  if (sort_bits(sid) <= SIZEOFUINT64INBITS)
    return (uint64_t*) *words;

  line = allocate_line();

  set_nid(line, 0);
  set_op(line, (char*) 0);
  set_sid(line, sid);
  set_arg1(line, words);

  return line;
}

uint64_t* word_of(uint64_t* line, uint64_t i) {
  if (is_wide(line))
    return (uint64_t*) *(get_arg1(line) + i);
  else
    return line;
}

uint64_t* zero_word(uint64_t bits) {
  return new_constant(OP_CONSTD, sid_of_bits(bits), 0, "zero");
}

uint64_t* bits_of_line(uint64_t* line, uint64_t from, uint64_t bits) {
  uint64_t* low;
  uint64_t* high;
  uint64_t i;
  uint64_t have;

  // at most 64 bits of a word, from this one on, are bits of one of its words
  // or of two

  i = from / SIZEOFUINT64INBITS;

  from = from % SIZEOFUINT64INBITS;

  low = word_of(line, i);

  have = sort_bits(get_sid(low)) - from;

  if (bits <= have) {
    if (bits == sort_bits(get_sid(low)))
      return low;

    return new_slice(sid_of_bits(bits), low, from + bits - 1, from, "bits of a word");
  }

  if (from > 0)
    low = new_slice(sid_of_bits(have), low, from + have - 1, from, "bits of a word");

  high = word_of(line, i + 1);

  if (bits - have < sort_bits(get_sid(high)))
    high = new_slice(sid_of_bits(bits - have), high, bits - have - 1, 0, "bits of the next word");

  return new_binary(OP_CONCAT, sid_of_bits(bits), high, low, "bits of two words");
}

uint64_t digit_of(uint64_t c, uint64_t base) {
  uint64_t digit;

  digit = base;

  if (c >= 97)
    digit = c - 87;
  else if (c >= 65)
    digit = c - 55;
  else if (c >= 48)
    if (c <= 57)
      digit = c - 48;

  if (digit >= base)
    parse_error("digit expected");

  return digit;
}

uint64_t* wide_constant(char* op, uint64_t* sid, char* token) {
  uint64_t* halves;
  uint64_t* words;
  uint64_t number;
  uint64_t half;
  uint64_t base;
  uint64_t negative;
  uint64_t carry;
  uint64_t bits;
  uint64_t i;
  uint64_t j;

  // the number is read into halves of words, the lowest first, so that a half
  // times the base and a carry is a word

  half = two_to_the_power_of(SIZEOFUINT64INBITS / 2);

  number = 2 * number_of_words(sort_bits(sid));

  halves = zmalloc(number * sizeof(uint64_t));

  if (op == OP_CONSTD)
    base = 10;
  else if (op == OP_CONSTH)
    base = 16;
  else
    base = 2;

  i = 0;

  negative = 0;

  if (op == OP_CONSTD)
    if (load_character(token, 0) == 45) {
      negative = 1;

      i = 1;
    }

  if (load_character(token, i) == 0)
    parse_error("number expected");

  while (load_character(token, i) != 0) {
    carry = digit_of(load_character(token, i), base);

    j = 0;

    while (j < number) {
      carry = *(halves + j) * base + carry;

      *(halves + j) = carry % half;

      carry = carry / half;

      j = j + 1;
    }

    i = i + 1;
  }

  if (negative) {
    // all bits negated, and one more
    carry = 1;

    j = 0;

    while (j < number) {
      carry = half - 1 - *(halves + j) + carry;

      *(halves + j) = carry % half;

      carry = carry / half;

      j = j + 1;
    }
  }

  words = new_words(sid);

  i = 0;

  while (i < number / 2) {
    bits = bits_of_word(sort_bits(sid), i);

    carry = *(halves + 2 * i + 1) * half + *(halves + 2 * i);

    if (bits < SIZEOFUINT64INBITS)
      carry = carry % two_to_the_power_of(bits);

    *(words + i) = (uint64_t) new_constant(OP_CONSTD, sid_of_bits(bits), carry, "word of a constant");

    i = i + 1;
  }

  return line_of_words(sid, words);
}

uint64_t* word_constant(char* op, uint64_t* sid, char* token, char* comment) {
  uint64_t value;

  if (sort_bits(sid) > SIZEOFUINT64INBITS)
    return wide_constant(op, sid, token);

  if (op == OP_CONSTD)
    value = parse_decimal(token);
  else if (op == OP_CONSTH)
    value = parse_hexadecimal(token);
  else
    value = parse_binary(token);

  return new_constant(op, sid, value, comment);
}

char* symbol_of_word(char* symbol, uint64_t bits, uint64_t i) {
  char* name;

  // x[127:64] for the second word of x

  if (symbol == (char*) 0)
    return symbol;

  name = string_alloc(string_length(symbol) + 48);

  sprintf(name, "%s[%lu:%lu]", symbol, i * SIZEOFUINT64INBITS + bits_of_word(bits, i) - 1, i * SIZEOFUINT64INBITS);

  return name;
}

uint64_t* word_input(char* op, uint64_t* sid, char* symbol, char* comment) {
  uint64_t* words;
  uint64_t* word_sid;
  uint64_t bits;
  uint64_t i;

  bits = sort_bits(sid);

  if (bits <= SIZEOFUINT64INBITS) {
    if (op == OP_STATE)
      number_of_states = number_of_states + 1;

    return new_input(op, sid, symbol, comment);
  }

  words = new_words(sid);

  i = 0;

  while (i < number_of_words(bits)) {
    word_sid = sid_of_bits(bits_of_word(bits, i));

    *(words + i) = (uint64_t) new_input(op, word_sid, symbol_of_word(symbol, bits, i), comment);

    if (op == OP_STATE)
      number_of_states = number_of_states + 1;

    i = i + 1;
  }

  return line_of_words(sid, words);
}

uint64_t* word_transition(char* op, uint64_t* sid, uint64_t* state, uint64_t* value, char* comment) {
  uint64_t* line;
  uint64_t bits;
  uint64_t i;

  // init and next, word by word; the line of the last word is returned

  bits = sort_bits(sid);

  line = UNUSED;

  i = 0;

  while (or(i == 0, i < number_of_words(bits))) {
    if (get_op(word_of(state, i)) != OP_STATE)
      parse_error("init or next of non-state");

    if (bits > SIZEOFUINT64INBITS)
      sid = sid_of_bits(bits_of_word(bits, i));

    if (op == OP_INIT) {
      line = new_init(sid, word_of(state, i), word_of(value, i), comment);

      number_of_inits = number_of_inits + 1;
    } else {
      line = new_next(sid, word_of(state, i), word_of(value, i), comment);

      number_of_nexts = number_of_nexts + 1;
    }

    i = i + 1;
  }

  return line;
}

uint64_t* word_bitwise(char* op, uint64_t* sid, uint64_t* left, uint64_t* right, char* comment) {
  uint64_t* words;
  uint64_t* word_sid;
  uint64_t i;

  // not, or a binary operator that takes a bit of each

  words = new_words(sid);

  i = 0;

  while (i < number_of_words(sort_bits(sid))) {
    word_sid = sid_of_bits(bits_of_word(sort_bits(sid), i));

    if (op == OP_NOT)
      *(words + i) = (uint64_t) new_unary(op, word_sid, word_of(left, i), comment);
    else
      *(words + i) = (uint64_t) new_binary(op, word_sid, word_of(left, i), word_of(right, i), comment);

    i = i + 1;
  }

  return line_of_words(sid, words);
}

uint64_t* word_sum(uint64_t* sid, uint64_t* left, uint64_t* right, uint64_t carry_in) {
  uint64_t* words;
  uint64_t* word_sid;
  uint64_t* bit_sid;
  uint64_t* carry;
  uint64_t* over;
  uint64_t* sum;
  uint64_t bits;
  uint64_t i;

  // word by word from the lowest: a sum that is less than what was added to
  // is one that did not fit, and carries one into the next word

  words = new_words(sid);

  bit_sid = sid_of_bits(1);

  carry = new_constant(OP_CONSTD, bit_sid, carry_in, "carry");

  i = 0;

  while (i < number_of_words(sort_bits(sid))) {
    bits = bits_of_word(sort_bits(sid), i);

    word_sid = sid_of_bits(bits);

    sum = new_binary(OP_ADD, word_sid, word_of(left, i), word_of(right, i), "sum of two words");

    over = new_binary(OP_ULT, bit_sid, sum, word_of(left, i), "does not fit");

    if (bits > 1)
      carry = new_ext(OP_UEXT, word_sid, carry, bits - 1, "carry");

    carry = new_binary(OP_ADD, word_sid, sum, carry, "with the carry");

    *(words + i) = (uint64_t) carry;

    carry = new_binary(OP_ULT, bit_sid, carry, sum, "does not fit with the carry");
    carry = new_binary(OP_OR, bit_sid, over, carry, "carry");

    i = i + 1;
  }

  return line_of_words(sid, words);
}

uint64_t* word_unary(char* op, uint64_t* sid, uint64_t* arg, char* comment) {
  uint64_t* zero;

  if (is_wide(arg) == 0)
    return new_unary(op, sid, arg, comment);

  if (op == OP_NOT)
    return word_bitwise(op, sid, arg, arg, comment);

  zero = wide_constant(OP_CONSTD, sid, "0");

  if (op == OP_INC)
    return word_sum(sid, arg, zero, 1);
  else if (op == OP_DEC)
    return word_sum(sid, arg, word_bitwise(OP_NOT, sid, zero, zero, "minus one"), 0);
  else
    return word_sum(sid, zero, word_bitwise(OP_NOT, sid, arg, arg, "negated"), 1);
}

uint64_t* fill_word(uint64_t* bit, uint64_t bits) {
  // so many copies of the bit, or zeros if there is none

  if (bit == UNUSED)
    return zero_word(bits);
  else if (bits == 1)
    return bit;
  else
    return new_ext(OP_SEXT, sid_of_bits(bits), bit, bits - 1, "copies of a bit");
}

uint64_t* word_right(uint64_t* sid, uint64_t* line, uint64_t by, uint64_t* bit) {
  uint64_t* words;
  uint64_t* high;
  uint64_t* low;
  uint64_t have;
  uint64_t from;
  uint64_t bits;
  uint64_t i;

  // the bits of the line from bit by on, as a word of the sort sid, with
  // copies of the bit, or zeros, above the last bit of the line: a slice, an
  // extension, and a shift to the right by a constant

  have = sort_bits(get_sid(line));

  words = new_words(sid);

  i = 0;

  while (i < number_of_words(sort_bits(sid))) {
    bits = bits_of_word(sort_bits(sid), i);

    from = i * SIZEOFUINT64INBITS + by;

    if (from >= have)
      *(words + i) = (uint64_t) fill_word(bit, bits);
    else if (from + bits <= have)
      *(words + i) = (uint64_t) bits_of_line(line, from, bits);
    else {
      low  = bits_of_line(line, from, have - from);
      high = fill_word(bit, from + bits - have);

      *(words + i) = (uint64_t) new_binary(OP_CONCAT, sid_of_bits(bits), high, low, "the last bits and more");
    }

    i = i + 1;
  }

  return line_of_words(sid, words);
}

uint64_t* word_left(uint64_t* sid, uint64_t* high, uint64_t* low, uint64_t by) {
  uint64_t* words;
  uint64_t* above;
  uint64_t* below;
  uint64_t from;
  uint64_t bits;
  uint64_t i;

  // the bits of high moved up by so many bits, above those of low, or of zeros
  // if there is none: a concatenation, and a shift to the left by a constant

  words = new_words(sid);

  i = 0;

  while (i < number_of_words(sort_bits(sid))) {
    bits = bits_of_word(sort_bits(sid), i);

    from = i * SIZEOFUINT64INBITS;

    if (from >= by)
      *(words + i) = (uint64_t) bits_of_line(high, from - by, bits);
    else {
      if (by - from < bits)
        above = bits_of_line(high, 0, from + bits - by);
      else
        above = UNUSED;

      if (above != UNUSED)
        bits = by - from;

      if (low == UNUSED)
        below = zero_word(bits);
      else
        below = bits_of_line(low, from, bits);

      if (above != UNUSED)
        below = new_binary(OP_CONCAT, sid_of_bits(bits_of_word(sort_bits(sid), i)), above, below, "bits of two words");

      *(words + i) = (uint64_t) below;
    }

    i = i + 1;
  }

  return line_of_words(sid, words);
}

uint64_t* word_slice(uint64_t* sid, uint64_t* arg, uint64_t u, uint64_t l, char* comment) {
  if (is_wide(arg) == 0)
    return new_slice(sid, arg, u, l, comment);
  else if (sort_bits(sid) != u - l + 1)
    parse_error("slice of another size than its sort");
  else if (u >= sort_bits(get_sid(arg)))
    parse_error("slice beyond its operand");

  return word_right(sid, arg, l, UNUSED);
}

uint64_t* word_ext(char* op, uint64_t* sid, uint64_t* arg, uint64_t w, char* comment) {
  uint64_t bits;

  if (sort_bits(sid) <= SIZEOFUINT64INBITS)
    return new_ext(op, sid, arg, w, comment);

  bits = sort_bits(get_sid(arg));

  if (bits + w != sort_bits(sid))
    parse_error("extension to another size than its sort");

  if (op == OP_SEXT)
    return word_right(sid, arg, 0, bits_of_line(arg, bits - 1, 1));
  else
    return word_right(sid, arg, 0, UNUSED);
}

uint64_t* word_ite(uint64_t* sid, uint64_t* condition, uint64_t* left, uint64_t* right, char* comment) {
  uint64_t* words;
  uint64_t* word_sid;
  uint64_t i;

  if (sort_bits(sid) <= SIZEOFUINT64INBITS)
    return new_ternary(OP_ITE, sid, condition, left, right, comment);

  words = new_words(sid);

  i = 0;

  while (i < number_of_words(sort_bits(sid))) {
    word_sid = sid_of_bits(bits_of_word(sort_bits(sid), i));

    *(words + i) = (uint64_t) new_ternary(OP_ITE, word_sid, condition, word_of(left, i), word_of(right, i), comment);

    i = i + 1;
  }

  return line_of_words(sid, words);
}

uint64_t* word_equal(uint64_t* left, uint64_t* right) {
  uint64_t* all;
  uint64_t* equal;
  uint64_t* bit_sid;
  uint64_t i;

  // two words are equal if all of their words are

  bit_sid = sid_of_bits(1);

  all = new_binary(OP_EQ, bit_sid, word_of(left, 0), word_of(right, 0), "equal words");

  i = 1;

  while (i < number_of_words(sort_bits(get_sid(left)))) {
    equal = new_binary(OP_EQ, bit_sid, word_of(left, i), word_of(right, i), "equal words");

    all = new_binary(OP_AND, bit_sid, all, equal, "all words are equal");

    i = i + 1;
  }

  return all;
}

uint64_t* word_less(uint64_t* left, uint64_t* right, char* op) {
  uint64_t* bit_sid;
  uint64_t* less;
  uint64_t* here;
  uint64_t* equal;
  uint64_t last;
  uint64_t i;

  // from the lowest word up: less in this word, or equal in it and less below.
  // Of signed words only the last one has a sign, and is compared by op

  bit_sid = sid_of_bits(1);

  less = new_binary(OP_ULT, bit_sid, word_of(left, 0), word_of(right, 0), "less in the lowest word");

  last = number_of_words(sort_bits(get_sid(left))) - 1;

  i = 1;

  while (i <= last) {
    if (i < last)
      here = new_binary(OP_ULT, bit_sid, word_of(left, i), word_of(right, i), "less in this word");
    else
      here = new_binary(op, bit_sid, word_of(left, i), word_of(right, i), "less in the last word");

    equal = new_binary(OP_EQ, bit_sid, word_of(left, i), word_of(right, i), "equal in this word");

    less = new_binary(OP_AND, bit_sid, equal, less, "and less below");
    less = new_binary(OP_OR, bit_sid, here, less, "less so far");

    i = i + 1;
  }

  return less;
}

uint64_t* word_compare(char* op, uint64_t* left, uint64_t* right) {
  uint64_t* line;
  uint64_t* bit_sid;

  // all comparisons are equal and less, or not

  if (sort_bits(get_sid(left)) != sort_bits(get_sid(right)))
    parse_error("comparison of words of different sizes");

  if (op == OP_EQ)
    return word_equal(left, right);
  else if (op == OP_NEQ)
    line = word_equal(left, right);
  else if (op == OP_ULT)
    return word_less(left, right, OP_ULT);
  else if (op == OP_UGT)
    return word_less(right, left, OP_ULT);
  else if (op == OP_SLT)
    return word_less(left, right, OP_SLT);
  else if (op == OP_SGT)
    return word_less(right, left, OP_SLT);
  else if (op == OP_ULTE)
    line = word_less(right, left, OP_ULT);
  else if (op == OP_UGTE)
    line = word_less(left, right, OP_ULT);
  else if (op == OP_SLTE)
    line = word_less(right, left, OP_SLT);
  else
    line = word_less(left, right, OP_SLT);

  bit_sid = sid_of_bits(1);

  return new_unary(OP_NOT, bit_sid, line, "not");
}

uint64_t constant_amount(uint64_t* line) {
  uint64_t bits;
  uint64_t i;

  // the value of a wide constant, at most the number of its bits, which shifts
  // everything out, or one more if the line is no constant

  bits = sort_bits(get_sid(line));

  i = 0;

  while (i < number_of_words(bits)) {
    if (is_constant_op(get_op(word_of(line, i))) == 0)
      return bits + 1;

    i = i + 1;
  }

  i = 1;

  while (i < number_of_words(bits)) {
    if ((uint64_t) get_arg1(word_of(line, i)) != 0)
      return bits;

    i = i + 1;
  }

  if ((uint64_t) get_arg1(word_of(line, 0)) > bits)
    return bits;

  return (uint64_t) get_arg1(word_of(line, 0));
}

uint64_t* word_moved(char* op, uint64_t* line, uint64_t by, uint64_t* sign) {
  if (op == OP_SLL)
    return word_left(get_sid(line), line, UNUSED, by);
  else
    return word_right(get_sid(line), line, by, sign);
}

uint64_t* word_shift(char* op, uint64_t* line, uint64_t* amount) {
  uint64_t* sid;
  uint64_t* sign;
  uint64_t* bit;
  uint64_t* moved;
  uint64_t* rest;
  uint64_t bits;
  uint64_t by;
  uint64_t i;

  // by a constant the bits are others; if not, there is a choice per bit of
  // the amount, to move by a power of two or not, and with a higher bit of the
  // amount everything is moved out

  sid  = get_sid(line);
  bits = sort_bits(sid);

  sign = UNUSED;

  if (op == OP_SRA)
    sign = bits_of_line(line, bits - 1, 1);

  by = constant_amount(amount);

  if (by == 0)
    return line;
  else if (by <= bits)
    return word_moved(op, line, by, sign);

  by = 1;

  i = 0;

  while (by < bits) {
    moved = word_moved(op, line, by, sign);

    bit = bits_of_line(amount, i, 1);

    line = word_ite(sid, bit, moved, line, "moved or not");

    by = 2 * by;

    i = i + 1;
  }

  moved = word_moved(op, line, bits, sign);

  // the bits of the amount from the i-th on

  rest = word_right(sid, amount, i, UNUSED);

  rest = word_equal(rest, wide_constant(OP_CONSTD, sid, "0"));

  return word_ite(sid, rest, line, moved, "moved out");
}

uint64_t* half_word(uint64_t* line, uint64_t i) {
  uint64_t bits;

  // the i-th 32 bits of a word, as a word of 64 bits

  bits = sort_bits(get_sid(line)) - i * (SIZEOFUINT64INBITS / 2);

  if (bits > SIZEOFUINT64INBITS / 2)
    bits = SIZEOFUINT64INBITS / 2;

  line = bits_of_line(line, i * (SIZEOFUINT64INBITS / 2), bits);

  return new_ext(OP_UEXT, sid_of_bits(SIZEOFUINT64INBITS), line, SIZEOFUINT64INBITS - bits, "half of a word");
}

uint64_t* word_product(uint64_t* sid, uint64_t* left, uint64_t* right) {
  uint64_t* sum;
  uint64_t* product;
  uint64_t* factor;
  uint64_t* other;
  uint64_t halves;
  uint64_t i;
  uint64_t j;

  // as by hand, with 32 bits as a digit, so that the product of two digits is
  // a word

  halves = (sort_bits(sid) + SIZEOFUINT64INBITS / 2 - 1) / (SIZEOFUINT64INBITS / 2);

  sum = wide_constant(OP_CONSTD, sid, "0");

  i = 0;

  while (i < halves) {
    factor = half_word(left, i);

    j = 0;

    while (i + j < halves) {
      other = half_word(right, j);

      product = new_binary(OP_MUL, sid_of_bits(SIZEOFUINT64INBITS), factor, other, "product of two halves");

      product = word_right(sid, product, 0, UNUSED);

      if (i + j > 0)
        product = word_left(sid, product, UNUSED, (i + j) * (SIZEOFUINT64INBITS / 2));

      sum = word_sum(sid, sum, product, 0);

      j = j + 1;
    }

    i = i + 1;
  }

  return sum;
}

uint64_t is_comparison_op(char* op) {
  if (or(op == OP_EQ, op == OP_NEQ))
    return 1;
  else if (or(op == OP_ULT, op == OP_UGT))
    return 1;
  else if (or(op == OP_ULTE, op == OP_UGTE))
    return 1;
  else if (or(op == OP_SLT, op == OP_SGT))
    return 1;
  else
    return or(op == OP_SLTE, op == OP_SGTE);
}

uint64_t* word_binary(char* op, uint64_t* sid, uint64_t* left, uint64_t* right, char* comment) {
  if (op == OP_CONCAT) {
    if (sort_bits(sid) <= SIZEOFUINT64INBITS)
      return new_binary(op, sid, left, right, comment);
    else if (sort_bits(get_sid(left)) + sort_bits(get_sid(right)) != sort_bits(sid))
      parse_error("concatenation of another size than its sort");

    return word_left(sid, left, right, sort_bits(get_sid(right)));
  } else if (is_wide(left) == 0)
    return new_binary(op, sid, left, right, comment);
  else if (is_comparison_op(op))
    return word_compare(op, left, right);
  else if (or(op == OP_AND, or(op == OP_OR, op == OP_XOR)))
    return word_bitwise(op, sid, left, right, comment);
  else if (op == OP_ADD)
    return word_sum(sid, left, right, 0);
  else if (op == OP_SUB)
    return word_sum(sid, left, word_bitwise(OP_NOT, sid, right, right, "negated"), 1);
  else if (or(op == OP_SLL, or(op == OP_SRL, op == OP_SRA)))
    return word_shift(op, left, right);
  else if (op == OP_MUL)
    return word_product(sid, left, right);

  printf("%s: operator %s on bit vectors of more than 64 bits is not supported, in line %lu\n", selfie_name, op, model_line);

  exit(EXITCODE_SYSTEMERROR);
}

uint64_t* word_property(char* op, uint64_t* arg, char* symbol, char* comment) {
  if (is_wide(arg)) {
    if (op != OP_OUTPUT)
      parse_error("property of more than one bit");

    // an output says nothing about the model
    arg = word_of(arg, 0);
  }

  return new_property(op, arg, symbol, comment);
}

uint64_t* line_of_token(char* token) {
  uint64_t* line;

  if (token == (char*) 0)
    parse_error("nid expected");

  if (load_character(token, 0) == 45) {
    // a negated operand, -nid, is the bitwise negation of nid
    line = line_of_nid(0 - parse_decimal(token));

    if (line == UNUSED)
      parse_error("undefined nid");

    return word_unary(OP_NOT, get_sid(line), line, "negated operand");
  }

  line = line_of_nid(parse_decimal(token));

  if (line == UNUSED)
    parse_error("undefined nid");

  return line;
}

void number_nids() {
  uint64_t* line;
  uint64_t nid;

  // a nid may be that of a wide word, which is no line of the model, or of
  // bits of it that are a line with a nid of its own already

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_nid(line) != nid)
        *(nid_lines + nid) = 0;

    nid = nid + 1;
  }

  // the lines that the parser made for a negated operand, an operator that
  // rotor does not write, or a wide word get nids after the last one of the
  // model, since what is evaluated is remembered by nid

  line = last_line;

  while (line != UNUSED) {
    if (get_nid(line) == 0) {
      set_line_of_nid(max_nid + 1, line);

      set_nid(line, max_nid);
    }

    line = get_pred(line);
  }

  // the last init line of a state is its init line

  line = last_line;

  while (line != UNUSED) {
    if (get_op(line) == OP_INIT)
      if (*(init_lines + get_nid(get_arg1(line))) == 0)
        *(init_lines + get_nid(get_arg1(line))) = (uint64_t) line;

    line = get_pred(line);
  }
}

uint64_t* ones_of(uint64_t* sid) {
  // the constant with all bits of the bit-vector sort sid set
  if (sort_bits(sid) > SIZEOFUINT64INBITS)
    return wide_constant(OP_CONSTD, sid, "-1");
  else if (eval_bitvec_size(sid) == SIZEOFUINT64INBITS)
    return new_constant(OP_CONSTD, sid, 0 - 1, "ones");
  else
    return new_constant(OP_CONSTD, sid, two_to_the_power_of(eval_bitvec_size(sid)) - 1, "ones");
}

uint64_t* parse_derived(char* token) {
  uint64_t* sid;
  uint64_t* arg1;
  uint64_t* arg2;
  uint64_t* line;
  uint64_t  i;

  // an operator of BTOR2 that rotor does not write, as the lines of
  // operators that it does write, or UNUSED: the model stays a model of
  // the operators that bitr evaluates and blasts

  if (string_compare(token, "ones")) {
    sid = line_of_token(scan_token());

    scan_comment();

    return ones_of(sid);
  } else if (string_compare(token, "redor")) {
    // some bit is set: the word is not zero
    sid  = line_of_token(scan_token());
    arg1 = line_of_token(scan_token());

    scan_comment();

    return word_binary(OP_NEQ, sid, arg1, word_constant(OP_CONSTD, get_sid(arg1), "0", "zero"), "redor");
  } else if (string_compare(token, "redand")) {
    // all bits are set
    sid  = line_of_token(scan_token());
    arg1 = line_of_token(scan_token());

    scan_comment();

    return word_binary(OP_EQ, sid, arg1, ones_of(get_sid(arg1)), "redand");
  } else if (string_compare(token, "redxor")) {
    // the parity of the bits, bit by bit
    sid  = line_of_token(scan_token());
    arg1 = line_of_token(scan_token());

    scan_comment();

    line = word_slice(sid, arg1, 0, 0, "redxor");

    i = 1;

    while (i < sort_bits(get_sid(arg1))) {
      line = new_binary(OP_XOR, sid, line, word_slice(sid, arg1, i, i, "redxor"), "redxor");

      i = i + 1;
    }

    return line;
  } else if (string_compare(token, "xnor")) {
    sid  = line_of_token(scan_token());
    arg1 = line_of_token(scan_token());
    arg2 = line_of_token(scan_token());

    scan_comment();

    return word_unary(OP_NOT, sid, word_binary(OP_XOR, sid, arg1, arg2, "xnor"), "xnor");
  } else if (string_compare(token, "nand")) {
    sid  = line_of_token(scan_token());
    arg1 = line_of_token(scan_token());
    arg2 = line_of_token(scan_token());

    scan_comment();

    return word_unary(OP_NOT, sid, word_binary(OP_AND, sid, arg1, arg2, "nand"), "nand");
  } else if (string_compare(token, "nor")) {
    sid  = line_of_token(scan_token());
    arg1 = line_of_token(scan_token());
    arg2 = line_of_token(scan_token());

    scan_comment();

    return word_unary(OP_NOT, sid, word_binary(OP_OR, sid, arg1, arg2, "nor"), "nor");
  }

  return UNUSED;
}

char* canonical_op(char* token) {
  if (string_compare(token, OP_SORT)) return OP_SORT;
  if (string_compare(token, OP_ZERO)) return OP_ZERO;
  if (string_compare(token, OP_ONE)) return OP_ONE;
  if (string_compare(token, OP_CONST)) return OP_CONST;
  if (string_compare(token, OP_CONSTD)) return OP_CONSTD;
  if (string_compare(token, OP_CONSTH)) return OP_CONSTH;
  if (string_compare(token, OP_INPUT)) return OP_INPUT;
  if (string_compare(token, OP_STATE)) return OP_STATE;
  if (string_compare(token, OP_INIT)) return OP_INIT;
  if (string_compare(token, OP_NEXT)) return OP_NEXT;
  if (string_compare(token, OP_SEXT)) return OP_SEXT;
  if (string_compare(token, OP_UEXT)) return OP_UEXT;
  if (string_compare(token, OP_SLICE)) return OP_SLICE;
  if (string_compare(token, OP_NOT)) return OP_NOT;
  if (string_compare(token, OP_INC)) return OP_INC;
  if (string_compare(token, OP_DEC)) return OP_DEC;
  if (string_compare(token, OP_NEG)) return OP_NEG;
  if (string_compare(token, OP_IMPLIES)) return OP_IMPLIES;
  if (string_compare(token, OP_EQ)) return OP_EQ;
  if (string_compare(token, OP_NEQ)) return OP_NEQ;
  if (string_compare(token, OP_SGT)) return OP_SGT;
  if (string_compare(token, OP_UGT)) return OP_UGT;
  if (string_compare(token, OP_SGTE)) return OP_SGTE;
  if (string_compare(token, OP_UGTE)) return OP_UGTE;
  if (string_compare(token, OP_SLT)) return OP_SLT;
  if (string_compare(token, OP_ULT)) return OP_ULT;
  if (string_compare(token, OP_SLTE)) return OP_SLTE;
  if (string_compare(token, OP_ULTE)) return OP_ULTE;
  if (string_compare(token, OP_AND)) return OP_AND;
  if (string_compare(token, OP_OR)) return OP_OR;
  if (string_compare(token, OP_XOR)) return OP_XOR;
  if (string_compare(token, OP_SLL)) return OP_SLL;
  if (string_compare(token, OP_SRL)) return OP_SRL;
  if (string_compare(token, OP_SRA)) return OP_SRA;
  if (string_compare(token, OP_ADD)) return OP_ADD;
  if (string_compare(token, OP_SUB)) return OP_SUB;
  if (string_compare(token, OP_MUL)) return OP_MUL;
  if (string_compare(token, OP_SDIV)) return OP_SDIV;
  if (string_compare(token, OP_UDIV)) return OP_UDIV;
  if (string_compare(token, OP_SREM)) return OP_SREM;
  if (string_compare(token, OP_UREM)) return OP_UREM;
  if (string_compare(token, OP_CONCAT)) return OP_CONCAT;
  if (string_compare(token, OP_READ)) return OP_READ;
  if (string_compare(token, OP_ITE)) return OP_ITE;
  if (string_compare(token, OP_WRITE)) return OP_WRITE;
  if (string_compare(token, OP_BAD)) return OP_BAD;
  if (string_compare(token, OP_CONSTRAINT)) return OP_CONSTRAINT;
  if (string_compare(token, OP_OUTPUT)) return OP_OUTPUT;

  return (char*) 0;
}

void parse_error(char* message) {
  printf("%s: syntax error in %s in line %lu: %s\n", selfie_name, model_name, model_line, message);

  exit(EXITCODE_PARSERERROR);
}

void parse_model() {
  char* token;
  uint64_t nid;
  char* op;
  uint64_t* sid;
  uint64_t* line;
  uint64_t* arg1;
  uint64_t* arg2;
  uint64_t* arg3;
  uint64_t  value;
  uint64_t  u;
  uint64_t  l;
  char* symbol;
  char* comment;

  model_text = (char*) read_whole_file(model_name);
  model_pos  = 0;
  model_line = 1;

  // keep the model as written: no structural sharing
  reuse_lines = 0;

  word_sids = zmalloc((SIZEOFUINT64INBITS + 1) * sizeof(uint64_t*));

  while (model_pos < model_size) {
    skip_blanks();

    if (at_end_of_line()) {
      skip_line();
    } else if (model_character() == 59) {
      // comment line
      skip_line();
    } else {
      token = scan_token();

      nid = parse_decimal(token);

      token = scan_token();

      if (token == (char*) 0)
        parse_error("operator expected");

      op = canonical_op(token);

      line = UNUSED;

      if (op == (char*) 0) {
        line = parse_derived(token);

        if (line == UNUSED)
          parse_error("unknown operator");
      } else if (op == OP_SORT) {
        token = scan_token();

        if (token == (char*) 0)
          parse_error("sort kind expected");

        if (string_compare(token, "bitvec")) {
          value = parse_decimal(scan_token());

          comment = scan_comment();

          line = new_bitvec(value, comment);

          if (value == 1)
            if (SID_BOOLEAN == UNUSED)
              SID_BOOLEAN = line;

          if (value <= SIZEOFUINT64INBITS)
            if (*(word_sids + value) == 0)
              *(word_sids + value) = (uint64_t) line;
        } else if (string_compare(token, "array")) {
          arg2 = line_of_token(scan_token());
          arg3 = line_of_token(scan_token());

          if (or(is_bitvector(arg2) == 0, is_bitvector(arg3) == 0)) {
            printf("%s: arrays of arrays are not supported, in line %lu\n", selfie_name, nid);

            exit(EXITCODE_SYSTEMERROR);
          } else if (or(sort_bits(arg2) > SIZEOFUINT64INBITS, sort_bits(arg3) > SIZEOFUINT64INBITS)) {
            printf("%s: arrays of bit vectors of more than 64 bits are not supported, in line %lu\n", selfie_name, nid);

            exit(EXITCODE_SYSTEMERROR);
          }

          comment = scan_comment();

          line = new_array(arg2, arg3, comment);
        } else
          parse_error("bitvec or array expected");

        number_of_sorts = number_of_sorts + 1;
      } else if (or(is_constant_op(op), or(op == OP_ZERO, op == OP_ONE))) {
        sid = line_of_token(scan_token());

        if (op == OP_ZERO) {
          // zero and one are decimal constants in the model
          op = OP_CONSTD;

          token = "0";
        } else if (op == OP_ONE) {
          op = OP_CONSTD;

          token = "1";
        } else {
          token = scan_token();

          if (token == (char*) 0)
            parse_error("constant expected");
        }

        comment = scan_comment();

        line = word_constant(op, sid, token, comment);
      } else if (is_input_op(op)) {
        sid = line_of_token(scan_token());

        symbol = scan_token();

        comment = scan_comment();

        line = word_input(op, sid, symbol, comment);
      } else if (op == OP_INIT) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());
        arg2 = line_of_token(scan_token());

        comment = scan_comment();

        line = word_transition(op, sid, arg1, arg2, comment);
      } else if (op == OP_NEXT) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());
        arg2 = line_of_token(scan_token());

        comment = scan_comment();

        line = word_transition(op, sid, arg1, arg2, comment);
      } else if (is_property_op(op)) {
        arg1 = line_of_token(scan_token());

        symbol = scan_token();

        comment = scan_comment();

        line = word_property(op, arg1, symbol, comment);

        if (op == OP_BAD)
          number_of_bads = number_of_bads + 1;
        else
          number_of_constraints = number_of_constraints + 1;
      } else if (op == OP_OUTPUT) {
        // a named value
        arg1 = line_of_token(scan_token());

        symbol = scan_token();

        comment = scan_comment();

        line = word_property(op, arg1, symbol, comment);
      } else if (op == OP_SEXT) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());

        value = parse_decimal(scan_token());

        comment = scan_comment();

        line = word_ext(op, sid, arg1, value, comment);
      } else if (op == OP_UEXT) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());

        value = parse_decimal(scan_token());

        comment = scan_comment();

        line = word_ext(op, sid, arg1, value, comment);
      } else if (op == OP_SLICE) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());

        u = parse_decimal(scan_token());
        l = parse_decimal(scan_token());

        comment = scan_comment();

        line = word_slice(sid, arg1, u, l, comment);
      } else if (is_unary_op(op)) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());

        comment = scan_comment();

        line = word_unary(op, sid, arg1, comment);
      } else if (op == OP_ITE) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());
        arg2 = line_of_token(scan_token());
        arg3 = line_of_token(scan_token());

        comment = scan_comment();

        line = word_ite(sid, arg1, arg2, arg3, comment);
      } else if (op == OP_WRITE) {
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());
        arg2 = line_of_token(scan_token());
        arg3 = line_of_token(scan_token());

        comment = scan_comment();

        line = new_ternary(op, sid, arg1, arg2, arg3, comment);
      } else {
        // read, concat, and binary operators
        sid  = line_of_token(scan_token());
        arg1 = line_of_token(scan_token());
        arg2 = line_of_token(scan_token());

        comment = scan_comment();

        line = word_binary(op, sid, arg1, arg2, comment);
      }

      set_line_of_nid(nid, line);

      if (get_nid(line) == 0)
        if (is_wide(line) == 0)
          set_nid(line, nid);

      skip_line();
    }
  }

  number_nids();

  printf("%s: %lu lines with %lu sorts, %lu states, %lu inits, %lu nexts, %lu bads, and %lu constraints parsed from %s\n", selfie_name,
    number_of_lines, number_of_sorts, number_of_states, number_of_inits, number_of_nexts, number_of_bads, number_of_constraints, model_name);
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ---------------------------- LOADERS ----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t* find_state(char* symbol) {
  uint64_t nid;
  uint64_t* line;

  // the state with the given symbol, or 0

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE)
        if ((char*) get_arg1(line) != (char*) 0)
          if (string_compare((char*) get_arg1(line), symbol))
            return line;

    nid = nid + 1;
  }

  return UNUSED;
}

uint64_t array_elements(uint64_t* state_nid) {
  return two_to_the_power_of(eval_array_size(get_sid(state_nid)));
}

uint64_t array_element_size(uint64_t* state_nid) {
  return eval_element_size(get_sid(state_nid));
}

void load_words(uint64_t* state_nid, uint64_t start, uint64_t size, uint64_t binary) {
  uint64_t element_bytes;
  uint64_t elements;
  uint64_t offset;
  uint64_t index;
  uint64_t word;

  // writes the words of a loaded code (binary == 1) or data (binary == 0)
  // segment of size bytes into the array state, element by element, and
  // checks the words the state already holds

  element_bytes = array_element_size(state_nid) / 8;
  elements      = array_elements(state_nid);

  offset = 0;

  while (offset < size) {
    index = offset / element_bytes;

    if (index >= elements) {
      printf("%s: %s does not fit the %lu elements of %s\n", selfie_name, binary_file, elements, (char*) get_arg1(state_nid));

      exit(EXITCODE_BADARGUMENTS);
    }

    if (binary)
      word = load_instruction(offset);
    else
      word = load_data(offset);

    if (read_array_raw(state_nid, index) != 0)
      if (read_array_raw(state_nid, index) != word)
        mismatched_words = mismatched_words + 1;

    if (read_array_raw(state_nid, index) == word)
      checked_words = checked_words + 1;

    write_array_raw(state_nid, index, word);

    loaded_words = loaded_words + 1;

    offset = offset + element_bytes;
  }

  // unused since linear addresses are relative to the segment start
  start = start + 0;
}

void load_binary(char* name) {
  uint64_t* code_nid;
  uint64_t* data_nid;

  // code and data of the binary go into the live code and data segment states;
  // a model generated for the binary holds the same words already, which checks
  // the loader against rotor's initialization

  selfie_load(name);

  code_nid = find_state("core-0-loaded-code-segment");

  if (code_nid == UNUSED)
    code_nid = find_state("core-0-code-segment");

  data_nid = find_state("core-0-loaded-data-segment");

  if (data_nid == UNUSED)
    data_nid = find_state("core-0-zeroed-data-segment");

  if (code_nid == UNUSED) {
    printf("%s: no code segment state in %s\n", selfie_name, model_name);

    exit(EXITCODE_BADARGUMENTS);
  }

  load_words(code_nid, code_start, code_size, 1);

  *(uninitialized_states + get_nid(code_nid)) = 0;

  if (data_nid != UNUSED) {
    load_words(data_nid, data_start, data_size, 0);

    *(uninitialized_states + get_nid(data_nid)) = 0;
  }

  printf("%s: %lu words of %s loaded into %s, %lu words agreed, %lu words mismatched\n", selfie_name,
    loaded_words, name, model_name, checked_words, mismatched_words);

  if (mismatched_words > 0)
    exit(EXITCODE_SYSTEMERROR);
}

void load_input(char* name) {
  uint64_t* tapes_nid;
  uint64_t* ends_nid;
  uint64_t* heads_nid;
  uint64_t* buffer_nid;
  uint64_t* buffer;
  uint64_t  size;
  uint64_t  tape_words;
  uint64_t  words;
  uint64_t  i;

  // the file goes onto the input tape of standard input, with its size as
  // the file end; a RISC-U model reads its first byte from the input buffer

  buffer = read_whole_file(name);
  size   = model_size;

  tapes_nid = find_state("input-tapes");
  ends_nid  = find_state("tape-ends");
  heads_nid = find_state("tape-heads");

  if (tapes_nid != UNUSED) {
    // words per tape: all tape words over the number of tapes
    tape_words = array_elements(tapes_nid) / array_elements(heads_nid);

    words = round_up(size, WORDSIZE) / WORDSIZE;

    if (words > tape_words) {
      // reads beyond the tape are bad states, so only the beginning matters
      printf("%s: only the first %lu of %lu words of %s fit the input tape in %s\n", selfie_name, tape_words, words, name, model_name);

      words = tape_words;
    }

    i = 0;

    while (i < words) {
      write_array_raw(tapes_nid, i, *(buffer + i));

      i = i + 1;
    }

    write_array_raw(ends_nid, 0, size);

    // loaded input is not free
    *(uninitialized_states + get_nid(tapes_nid)) = 0;
    *(uninitialized_states + get_nid(ends_nid))  = 0;

    printf("%s: %lu bytes of %s put onto the input tape of %s\n", selfie_name, size, name, model_name);
  } else {
    buffer_nid = find_state("input-buffer");

    if (buffer_nid == UNUSED) {
      printf("%s: no input tape or buffer in %s\n", selfie_name, model_name);

      exit(EXITCODE_BADARGUMENTS);
    }

    if (size > 0)
      current_input = load_character((char*) buffer, 0);
    else
      current_input = 0;

    printf("%s: first byte %lu of %s put into the input buffer of %s\n", selfie_name, current_input, name, model_name);
  }
}

void load_files() {
  // each file goes into the model that has the states for it

  if (binary_file != (char*) 0) {
    if (find_state("core-0-loaded-code-segment") != UNUSED)
      load_binary(binary_file);
    else if (find_state("core-0-code-segment") != UNUSED)
      load_binary(binary_file);
  }

  if (input_file != (char*) 0) {
    if (find_state("input-tapes") != UNUSED)
      load_input(input_file);
    else if (find_state("input-buffer") != UNUSED)
      load_input(input_file);
  }

}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// --------------------------- SIMULATOR ---------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

void init_states() {
  uint64_t nid;
  uint64_t* line;
  uint64_t* sid;
  uint64_t* init_nid;

  // states are initialized in the order of their nids, states without
  // init to zero; the input buffer of RISC-U models and the code segment
  // are arrays the evaluator never copies

  uninitialized_states = zmalloc((nid_limit + 1) * sizeof(uint64_t));

  line = find_state("input-buffer");

  if (line != UNUSED)
    SID_INPUT_BUFFER = get_sid(line);

  line = find_state("core-0-code-segment");

  if (line != UNUSED)
    SID_CODE_STATE = get_sid(line);

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE) {
        init_nid = (uint64_t*) *(init_lines + nid);

        if (init_nid == UNUSED) {
          // free for bounded model checking, zero for simulation
          *(uninitialized_states + nid) = 1;

          sid = get_sid(line);

          if (is_bitvector(sid))
            init_nid = new_init(sid, line, new_constant(OP_CONSTD, sid, 0, "zero"), "uninitialized state zeroed");
          else
            init_nid = new_init(sid, line, new_constant(OP_CONSTD, get_arg3(sid), 0, "zero"), "uninitialized state zeroed");
        }

        eval_init(init_nid);
      }

    nid = nid + 1;
  }

  pc_state_nid = find_state("core-0-pc");
}

uint64_t check_properties() {
  uint64_t nid;
  uint64_t* line;
  uint64_t  condition;
  uint64_t* bad;

  // reports the first violated constraint, or else the first bad state,
  // see violated_property; returns 1 if any

  bad = UNUSED;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED) {
      if (get_op(line) == OP_BAD) {
        if (bad == UNUSED)
          if (eval_line(get_arg1(line)))
            bad = line;
      } else if (get_op(line) == OP_CONSTRAINT) {
        condition = eval_line(get_arg1(line));

        if (not(condition)) {
          printf("%s: constraint %s violated after %lu instructions\n", selfie_name, (char*) get_arg2(line), current_step + 1);

          return 1;
        }
      }
    }

    nid = nid + 1;
  }

  if (bad != UNUSED) {
    printf("%s: bad %s after %lu instructions\n", selfie_name, (char*) get_arg2(bad), current_step + 1);

    return 1;
  }

  return 0;
}

uint64_t simulate() {
  uint64_t nid;
  uint64_t* line;
  uint64_t  halt;

  // runs the model from its initial state until it halts, reaches a bad
  // state, or violates a constraint; the number of instructions executed
  // is the number of steps taken, counting the step a property stops

  printf("%s: ********************************************************************************\n", selfie_name);

  current_step = 0;
  next_step    = 0;

  while (1) {
    next_step = next_step + 1;

    if (printing_pc)
      if (pc_state_nid != UNUSED)
        printf("%s: pc 0x%lX at instruction %lu\n", selfie_name, get_state(pc_state_nid), current_step + 1);

    if (check_properties())
      return 1;

    if (max_steps > 0)
      if (current_step >= max_steps) {
        printf("%s: %lu instructions executed, bound reached\n", selfie_name, current_step);

        return 0;
      }

    halt = 1;

    nid = 1;

    while (nid <= max_nid) {
      line = line_of_nid(nid);

      if (line != UNUSED)
        if (get_op(line) == OP_NEXT)
          halt = halt * eval_next(line);

      nid = nid + 1;
    }

    if (halt) {
      printf("%s: halted after %lu instructions\n", selfie_name, current_step + 1);

      return 0;
    }

    nid = 1;

    while (nid <= max_nid) {
      line = line_of_nid(nid);

      if (line != UNUSED)
        if (get_op(line) == OP_NEXT)
          apply_next(line);

      nid = nid + 1;
    }

    nid = 1;

    while (nid <= max_nid) {
      line = line_of_nid(nid);

      if (line != UNUSED)
        if (get_op(line) == OP_STATE)
          // a state without next may have any value in the next step: it stays
          set_step(line, next_step);

      nid = nid + 1;
    }

    current_step = next_step;
  }
}

void link_nids() {
  uint64_t nid;
  uint64_t after;

  // per nid, the next nid that has a line: the nids of a model are far
  // apart, and a path taking a step looks at its lines, not at all nids

  nid_after = zmalloc((max_nid + 1) * sizeof(uint64_t));

  after = max_nid + 1;

  nid = max_nid;

  while (nid > 0) {
    *(nid_after + nid) = after;

    if (line_of_nid(nid) != UNUSED)
      after = nid;

    nid = nid - 1;
  }
}

uint64_t next_nid(uint64_t nid) {
  if (nid_after == (uint64_t*) 0)
    return nid + 1;
  else
    return *(nid_after + nid);
}

void collect_lines() {
  uint64_t nid;
  uint64_t* line;

  // the next, state, and property lines of the current model in the order of their nids

  next_lines     = zmalloc((max_nid + 1) * sizeof(uint64_t*));
  state_lines    = zmalloc((max_nid + 1) * sizeof(uint64_t*));
  property_lines = zmalloc((max_nid + 1) * sizeof(uint64_t*));

  number_of_next_lines     = 0;
  number_of_state_lines    = 0;
  number_of_property_lines = 0;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED) {
      if (get_op(line) == OP_NEXT) {
        *(next_lines + number_of_next_lines) = (uint64_t) line;

        number_of_next_lines = number_of_next_lines + 1;
      } else if (get_op(line) == OP_STATE) {
        *(state_lines + number_of_state_lines) = (uint64_t) line;

        number_of_state_lines = number_of_state_lines + 1;
      } else if (is_property_op(get_op(line))) {
        *(property_lines + number_of_property_lines) = (uint64_t) line;

        number_of_property_lines = number_of_property_lines + 1;
      }
    }

    nid = nid + 1;
  }
}

void need_line(uint64_t* line) {
  if (*(line_needed + get_nid(line)))
    return;

  *(line_needed + get_nid(line)) = 1;

  *(needed_lines + number_of_needed_lines) = (uint64_t) line;

  number_of_needed_lines = number_of_needed_lines + 1;
}

void need_arguments(uint64_t* line) {
  char* op;

  // the lines that the value of a line depends on, in the same step

  op = get_op(line);

  if (op == OP_STATE)
    return;
  else if (op == OP_INPUT)
    return;
  else if (is_constant_op(op))
    return;

  need_line(get_arg1(line));

  // the other arguments of these are numbers, or there are none

  if (op == OP_SEXT)
    return;
  else if (op == OP_UEXT)
    return;
  else if (op == OP_SLICE)
    return;
  else if (op == OP_NOT)
    return;
  else if (op == OP_INC)
    return;
  else if (op == OP_DEC)
    return;
  else if (op == OP_NEG)
    return;

  need_line(get_arg2(line));

  if (op == OP_ITE)
    need_line(get_arg3(line));
  else if (op == OP_WRITE)
    need_line(get_arg3(line));
}

void find_step_lines() {
  uint64_t* nexts;
  uint64_t* line;
  uint64_t i;

  // two worlds that differ only in a state that no bad state and no
  // constraint depends on, after any number of steps, are bad after the same
  // steps: such a state is not stepped. The model itself stays as it is, for
  // the reference

  step_lines = next_lines;

  number_of_step_lines = number_of_next_lines;

  if (path_cones == 0)
    return;

  line_needed  = zmalloc((max_nid + 1) * sizeof(uint64_t));
  needed_lines = smalloc((max_nid + 1) * sizeof(uint64_t*));

  // per nid of a state: its next line

  nexts = zmalloc((max_nid + 1) * sizeof(uint64_t*));

  i = 0;

  while (i < number_of_next_lines) {
    line = (uint64_t*) *(next_lines + i);

    *(nexts + get_nid(get_arg1(line))) = (uint64_t) line;

    i = i + 1;
  }

  number_of_needed_lines = 0;

  i = 0;

  while (i < number_of_property_lines) {
    need_line(get_arg1((uint64_t*) *(property_lines + i)));

    i = i + 1;
  }

  while (number_of_needed_lines > 0) {
    number_of_needed_lines = number_of_needed_lines - 1;

    line = (uint64_t*) *(needed_lines + number_of_needed_lines);

    measure_work = measure_work + 1;

    need_arguments(line);

    if (*(nexts + get_nid(line)) != 0)
      need_line(get_arg2((uint64_t*) *(nexts + get_nid(line))));
  }

  step_lines = smalloc((number_of_next_lines + 1) * sizeof(uint64_t*));

  number_of_step_lines = 0;

  i = 0;

  while (i < number_of_next_lines) {
    line = (uint64_t*) *(next_lines + i);

    if (*(line_needed + get_nid(get_arg1(line)))) {
      *(step_lines + number_of_step_lines) = (uint64_t) line;

      number_of_step_lines = number_of_step_lines + 1;
    }

    i = i + 1;
  }
}

uint64_t* violated_property() {
  uint64_t i;
  uint64_t* line;
  uint64_t* bad;

  // the first violated constraint of the current model, or else its first
  // bad state, or 0: a state that violates a constraint is not a state of
  // the model, so it is not a bad one either

  bad = UNUSED;

  i = 0;

  while (i < number_of_property_lines) {
    line = (uint64_t*) *(property_lines + i);

    if (get_op(line) == OP_BAD) {
      if (bad == UNUSED)
        if (eval_line(get_arg1(line)))
          bad = line;
    } else if (not(eval_line(get_arg1(line))))
      return line;

    i = i + 1;
  }

  return bad;
}

void apply_nexts() {
  uint64_t i;

  i = 0;

  while (i < number_of_next_lines) {
    apply_next((uint64_t*) *(next_lines + i));

    i = i + 1;
  }
}

void skip_nexts() {
  uint64_t i;

  // the current model does not take this step: its states keep their
  // values and move to the next step with all others

  i = 0;

  while (i < number_of_next_lines) {
    set_step((uint64_t*) *(next_lines + i), next_step);

    i = i + 1;
  }

  i = 0;

  while (i < number_of_state_lines) {
    set_step((uint64_t*) *(state_lines + i), next_step);

    i = i + 1;
  }
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// -------------------------- BIT BLASTER --------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t run_size(uint64_t kind, uint64_t size) {
  uint64_t needed;

  // the size to make a table of that has size words and is full. What is
  // made is never given back, so a table that doubles leaves as much
  // behind as it holds, and may be half empty. On one path a step adds to
  // a table about what the step before added: it is made as large as it
  // will be at the bound, if that is known, and a bit larger

  if (run_steps_left == 0)
    return 2 * size;

  if (*(run_added + kind) == 0)
    return 2 * size;

  needed = size + *(run_added + kind) * run_steps_left;

  needed = needed + needed / 32;

  if (needed < 2 * size)
    // the step before was not like this one, or a table grows by what is learned
    return 2 * size;
  else
    return needed;
}

void run_count(uint64_t kind, uint64_t words) {
  // the first words of a kind are not what a step adds

  if (*(run_words + kind) > 0)
    *(run_added + kind) = words - *(run_words + kind);

  *(run_words + kind) = words;
}

void run_again() {
  // the formula of the run is made anew: what it has after the next step is
  // not what that step added

  if (run_words == (uint64_t*) 0)
    return;

  *(run_words + RUN_VARIABLE) = 0;
  *(run_words + RUN_CLAUSE)   = 0;
  *(run_words + RUN_LITERAL)  = 0;
}

uint64_t run_at_bound(uint64_t kind, uint64_t steps_left) {
  return *(run_words + kind) + *(run_added + kind) * steps_left;
}

void run_step(uint64_t steps_left) {
  // a step of the only path ended

  if (run_words == (uint64_t*) 0) {
    run_words = zmalloc(RUN_KINDS * sizeof(uint64_t));
    run_added = zmalloc(RUN_KINDS * sizeof(uint64_t));
  }

  run_count(RUN_GATE, aig_nodes);

  if (carry_started) {
    run_count(RUN_VARIABLE, number_of_variables);

    // what is learned in a step says nothing about the next

    if (cnf_chooses) {
      run_count(RUN_CLAUSE, gate_clauses);
      run_count(RUN_LITERAL, gate_literals);
    } else {
      // a gate is a variable with three clauses of seven literals

      *(run_added + RUN_CLAUSE)  = 3 * *(run_added + RUN_VARIABLE);
      *(run_added + RUN_LITERAL) = 7 * *(run_added + RUN_VARIABLE);
    }
  }

  run_steps_left = steps_left;

  // where the bound is out of reach, tables of the size it needs are too

  if (steps_left > RUN_WORDS)
    run_steps_left = 0;
  else if (run_at_bound(RUN_GATE, steps_left) * GATE_WORDS
      + run_at_bound(RUN_VARIABLE, steps_left) * VARIABLE_WORDS
      + run_at_bound(RUN_CLAUSE, steps_left) * CLAUSE_WORDS
      + run_at_bound(RUN_LITERAL, steps_left) > RUN_WORDS)
    run_steps_left = 0;
}

uint64_t* extend_words(uint64_t* words, uint64_t used, uint64_t new_size) {
  uint64_t* bigger;

  // as grow_words, but what is beyond the words used is not cleared: who
  // uses it first writes it first, and memory not used is not touched

  bigger = smalloc(new_size * sizeof(uint64_t));

  if (used > 0)
    memcopy(bigger, words, used * sizeof(uint64_t));

  return bigger;
}

void clear_words(uint64_t* words, uint64_t from, uint64_t to) {
  while (from < to) {
    *(words + from) = 0;

    from = from + 1;
  }
}

uint64_t* grow_words(uint64_t* words, uint64_t old_size, uint64_t new_size) {
  uint64_t* bigger;

  bigger = zmalloc(new_size * sizeof(uint64_t));

  if (old_size > 0)
    memcopy(bigger, words, old_size * sizeof(uint64_t));

  return bigger;
}

// -----------------------------------------------------------------
// ------------------------------ AIG ------------------------------
// -----------------------------------------------------------------

// and-inverter graph: node 0 is the constant, literal 2 * node + sign,
// so literal 0 is false and literal 1 is true; and-nodes are hashed
// structurally and folded over constants, which is what collapses
// the model wherever the state is concrete

void init_aig() {
  aig_capacity = 65536;

  aig_left  = zmalloc(aig_capacity * sizeof(uint64_t));
  aig_right = zmalloc(aig_capacity * sizeof(uint64_t));

  aig_table_size = 131072;

  aig_table = zmalloc(aig_table_size * sizeof(uint64_t));

  aig_nodes = 1;
}

uint64_t aig_known(uint64_t l) {
  // true or false if the literal is known to be: with ask, a constant that
  // the loop found is known even without fold, where it is bits of the
  // input that stands for false

  if (blast_asks)
    if (aig_zero != 0)
      if (l / 2 == aig_zero / 2)
        return l - aig_zero;

  return l;
}

uint64_t aig_not(uint64_t l) {
  if (l % 2)
    return l - 1;
  else
    return l + 1;
}

uint64_t aig_new_node(uint64_t left, uint64_t right) {
  uint64_t size;

  if (aig_nodes == aig_capacity) {
    size = run_size(RUN_GATE, aig_capacity);

    aig_left  = extend_words(aig_left, aig_nodes, size);
    aig_right = extend_words(aig_right, aig_nodes, size);

    if (aig_mark != (uint64_t*) 0) {
      aig_mark = extend_words(aig_mark, aig_nodes, size);
      aig_var  = extend_words(aig_var, aig_nodes, size);
    }

    if (aig_assumed != (uint64_t*) 0) {
      aig_assumed = extend_words(aig_assumed, aig_nodes, size);

      cofactor_stamps = extend_words(cofactor_stamps, aig_nodes, size);
      cofactor_values = extend_words(cofactor_values, aig_nodes, size);
    }

    aig_capacity = size;
  }

  if (aig_mark != (uint64_t*) 0)
    *(aig_mark + aig_nodes) = 0;

  if (aig_assumed != (uint64_t*) 0) {
    *(aig_assumed + aig_nodes)     = 0;
    *(cofactor_stamps + aig_nodes) = 0;
  }

  *(aig_left + aig_nodes)  = left;
  *(aig_right + aig_nodes) = right;

  aig_nodes = aig_nodes + 1;

  return aig_nodes - 1;
}

uint64_t aig_input() {
  aig_inputs = aig_inputs + 1;

  return 2 * aig_new_node(AIG_INPUT, 0);
}

uint64_t aig_is_input(uint64_t node) {
  return *(aig_left + node) == AIG_INPUT;
}

uint64_t aig_hash(uint64_t a, uint64_t b) {
  return ((a * 6364136223846793005 + b * 1442695040888963407) / 65536) % aig_table_size;
}

void aig_rehash() {
  uint64_t n;
  uint64_t h;

  aig_table_size = 2 * run_size(RUN_GATE, aig_table_size / 2);

  aig_table = zmalloc(aig_table_size * sizeof(uint64_t));

  n = 1;

  while (n < aig_nodes) {
    if (not(aig_is_input(n))) {
      h = aig_hash(*(aig_left + n), *(aig_right + n));

      while (*(aig_table + h) != 0) {
        h = h + 1;

        if (h == aig_table_size)
          h = 0;
      }

      *(aig_table + h) = n;
    }

    n = n + 1;
  }
}

uint64_t aig_and(uint64_t a, uint64_t b) {
  uint64_t h;
  uint64_t n;

  // true and false themselves are no nodes: a conjunction with one of them
  // is the other literal, or false

  if (a == AIG_FALSE)
    return AIG_FALSE;
  else if (b == AIG_FALSE)
    return AIG_FALSE;
  else if (a == AIG_TRUE)
    return b;
  else if (b == AIG_TRUE)
    return a;

  if (blast_folds) {
    if (a == b)
      return a;
    else if (a == aig_not(b))
      return AIG_FALSE;
  }

  if (a > b) {
    h = a;
    a = b;
    b = h;
  }

  if (blast_hashes == 0) {
    // every conjunction is a node of its own
    n = aig_new_node(a, b);

    aig_ands = aig_ands + 1;

    return 2 * n;
  }

  h = aig_hash(a, b);

  n = *(aig_table + h);

  while (n != 0) {
    if (*(aig_left + n) == a)
      if (*(aig_right + n) == b) {
        if (cofactoring)
          // what the path assumes is constant
          return assumed_value(2 * n);

        return 2 * n;
      }

    h = h + 1;

    if (h == aig_table_size)
      h = 0;

    n = *(aig_table + h);
  }

  n = aig_new_node(a, b);

  *(aig_table + h) = n;

  aig_ands = aig_ands + 1;

  if (2 * aig_ands > aig_table_size)
    aig_rehash();

  return 2 * n;
}

uint64_t aig_or(uint64_t a, uint64_t b) {
  return aig_not(aig_and(aig_not(a), aig_not(b)));
}

uint64_t aig_or_ands(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
  uint64_t l;

  // (a and b) or (c and d), with the gate of a and b built first: the order
  // in which the arguments of a call are evaluated is not the same with all
  // compilers, and the gates of a model must be

  l = aig_and(a, b);

  return aig_or(l, aig_and(c, d));
}

uint64_t aig_xor(uint64_t a, uint64_t b) {
  if (a == AIG_FALSE)
    return b;
  else if (b == AIG_FALSE)
    return a;
  else if (a == AIG_TRUE)
    return aig_not(b);
  else if (b == AIG_TRUE)
    return aig_not(a);
  else if (a == b)
    return AIG_FALSE;
  else if (a == aig_not(b))
    return AIG_TRUE;

  return aig_or_ands(a, aig_not(b), aig_not(a), b);
}

uint64_t aig_mux(uint64_t s, uint64_t a, uint64_t b) {
  // s ? a : b
  if (s == AIG_TRUE)
    return a;
  else if (s == AIG_FALSE)
    return b;
  else if (a == b)
    return a;

  return aig_or_ands(s, a, aig_not(s), b);
}

// path assumptions: evaluating on a path, literals the path assumes are
// constants, and the first literal that a choice depends on but that
// the path does not assume yet is remembered as the place to split

void make_assumptions() {
  // the tables of what a path of the identity proof assumes, which a
  // model checker does not need

  if (aig_assumed == (uint64_t*) 0) {
    aig_assumed = zmalloc(aig_capacity * sizeof(uint64_t));

    cofactor_stamps = zmalloc(aig_capacity * sizeof(uint64_t));
    cofactor_values = zmalloc(aig_capacity * sizeof(uint64_t));
  }
}

uint64_t assumed_value(uint64_t l) {
  uint64_t v;

  v = *(aig_assumed + l / 2);

  if (v == 0)
    return l;
  else if (v == 1)
    return AIG_TRUE - l % 2;
  else
    return l % 2;
}

uint64_t assume_literal(uint64_t l) {
  uint64_t n;
  uint64_t v;

  // assumes l true; a true and-node makes its children true;
  // returns 0 if that contradicts the path

  make_assumptions();

  if (l == AIG_TRUE)
    return 1;
  else if (l == AIG_FALSE)
    return 0;

  n = l / 2;

  if (l % 2)
    v = 2;
  else
    v = 1;

  if (*(aig_assumed + n) != 0)
    return *(aig_assumed + n) == v;

  if (assumed_count == assumed_capacity) {
    if (assumed_capacity == 0)
      assumed_capacity = 1024;
    else
      assumed_capacity = 2 * assumed_capacity;

    assumed_nodes = grow_words(assumed_nodes, assumed_count, assumed_capacity);
  }

  *(aig_assumed + n) = v;

  *(assumed_nodes + assumed_count) = n;

  assumed_count = assumed_count + 1;

  assumption_epoch = assumption_epoch + 1;

  if (not(aig_is_input(n))) {
    if (v == 1) {
      if (not(assume_literal(*(aig_left + n))))
        return 0;

      return assume_literal(*(aig_right + n));
    } else if (assumed_value(*(aig_left + n)) == AIG_TRUE)
      return assume_literal(aig_not(*(aig_right + n)));
    else if (assumed_value(*(aig_right + n)) == AIG_TRUE)
      return assume_literal(aig_not(*(aig_left + n)));
  }

  return 1;
}

void undo_assumptions(uint64_t mark) {
  if (assumed_count > mark)
    assumption_epoch = assumption_epoch + 1;

  while (assumed_count > mark) {
    assumed_count = assumed_count - 1;

    *(aig_assumed + *(assumed_nodes + assumed_count)) = 0;
  }
}

uint64_t aig_cofactor(uint64_t l) {
  uint64_t n;
  uint64_t a;
  uint64_t b;
  uint64_t r;

  // the literal as the path sees it: equal to l wherever what the path
  // assumes holds, with all that the path assumes replaced by constants

  n = l / 2;

  if (n == 0)
    return l;

  make_assumptions();

  if (*(aig_assumed + n) != 0)
    return assumed_value(l);

  if (*(cofactor_stamps + n) == assumption_epoch)
    r = *(cofactor_values + n);
  else {
    if (aig_is_input(n))
      r = 2 * n;
    else {
      a = aig_cofactor(*(aig_left + n));

      if (a == AIG_FALSE)
        r = AIG_FALSE;
      else {
        b = aig_cofactor(*(aig_right + n));

        cofactoring = 1;

        r = aig_and(a, b);

        cofactoring = 0;
      }
    }

    // the nodes may have moved

    *(cofactor_stamps + n) = assumption_epoch;
    *(cofactor_values + n) = r;
  }

  if (l % 2)
    return aig_not(r);
  else
    return r;
}

uint64_t decide(uint64_t l) {
  // the literal a choice depends on, as the path sees it

  if (deciding) {
    l = aig_cofactor(l);

    if (l > AIG_TRUE)
      if (pending_split == 0)
        pending_split = l;
  }

  return l;
}

// -----------------------------------------------------------------
// -------------------------- BIT VECTORS --------------------------
// -----------------------------------------------------------------

// a bit vector is its width followed by one literal per bit, least
// significant first; bit vectors are built on a scratch stack and
// then interned, so that equal bit vectors are the same pointer

void init_bit_vectors() {
  bv_scratch = zmalloc(BV_SCRATCH_SIZE * sizeof(uint64_t));

  bv_store     = zmalloc(BV_STORE_CHUNK * sizeof(uint64_t));
  bv_store_top = 0;

  bv_table_size = 131072;

  bv_table = zmalloc(bv_table_size * sizeof(uint64_t));
}

uint64_t bv_width(uint64_t* bv) {
  return *bv;
}

uint64_t bv_lit(uint64_t* bv, uint64_t i) {
  return *(bv + 1 + i);
}

void bv_set(uint64_t* bv, uint64_t i, uint64_t l) {
  *(bv + 1 + i) = l;
}

uint64_t* bv_new(uint64_t w) {
  uint64_t* bv;

  if (bv_scratch_top + w + 1 > BV_SCRATCH_SIZE) {
    printf("%s: bit vector scratch stack overflow\n", selfie_name);

    exit(EXITCODE_OUTOFVIRTUALMEMORY);
  }

  bv = bv_scratch + bv_scratch_top;

  bv_scratch_top = bv_scratch_top + w + 1;

  *bv = w;

  return bv;
}

uint64_t bv_hash(uint64_t* bv) {
  uint64_t w;
  uint64_t h;
  uint64_t i;

  // every literal is multiplied, the last one too, and the high half is
  // added to the low half, which is the part of the hash the table uses

  w = *bv;
  h = w;
  i = 0;

  while (i < w) {
    h = (h + bv_lit(bv, i)) * 1099511628211;

    i = i + 1;
  }

  return (h + h / 4294967296) % bv_table_size;
}

uint64_t bv_equal(uint64_t* a, uint64_t* b) {
  uint64_t w;
  uint64_t i;

  w = *a;

  if (*b != w)
    return 0;

  i = 0;

  while (i < w) {
    if (bv_lit(a, i) != bv_lit(b, i))
      return 0;

    i = i + 1;
  }

  return 1;
}

void bv_rehash() {
  uint64_t* old_table;
  uint64_t old_size;
  uint64_t i;
  uint64_t* e;
  uint64_t h;

  old_table = bv_table;
  old_size  = bv_table_size;

  bv_table_size = 2 * bv_table_size;

  bv_table = zmalloc(bv_table_size * sizeof(uint64_t));

  i = 0;

  while (i < old_size) {
    e = (uint64_t*) *(old_table + i);

    if (e != (uint64_t*) 0) {
      h = bv_hash(e);

      while (*(bv_table + h) != 0) {
        h = h + 1;

        if (h == bv_table_size)
          h = 0;
      }

      *(bv_table + h) = (uint64_t) e;
    }

    i = i + 1;
  }
}

uint64_t* bv_intern(uint64_t* bv) {
  uint64_t h;
  uint64_t* e;
  uint64_t w;
  uint64_t i;

  // bv is the top of the scratch stack: pop it

  bv_scratch_top = ((uint64_t) bv - (uint64_t) bv_scratch) / sizeof(uint64_t);

  h = bv_hash(bv);

  e = (uint64_t*) *(bv_table + h);

  while (e != (uint64_t*) 0) {
    if (bv_equal(e, bv))
      return e;

    h = h + 1;

    if (h == bv_table_size)
      h = 0;

    e = (uint64_t*) *(bv_table + h);
  }

  w = *bv;

  if (bv_store_top + w + 1 > BV_STORE_CHUNK) {
    bv_store     = zmalloc(BV_STORE_CHUNK * sizeof(uint64_t));
    bv_store_top = 0;
  }

  e = bv_store + bv_store_top;

  bv_store_top = bv_store_top + w + 1;

  i = 0;

  while (i <= w) {
    *(e + i) = *(bv + i);

    i = i + 1;
  }

  *(bv_table + h) = (uint64_t) e;

  bv_count = bv_count + 1;
  bv_words = bv_words + w + 1;

  if (2 * bv_count > bv_table_size)
    bv_rehash();

  return e;
}

uint64_t* bv_constant(uint64_t value, uint64_t w) {
  uint64_t* r;
  uint64_t i;

  r = bv_new(w);

  if (blast_folds == 0)
    if (aig_zero == 0)
      // a constant is bits of an input that only the loop knows to be false,
      // so that nothing is concluded from it while the formula is built
      aig_zero = aig_input();

  i = 0;

  while (i < w) {
    if (blast_folds)
      bv_set(r, i, value % 2);
    else
      bv_set(r, i, aig_zero + value % 2);

    value = value / 2;

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t bv_is_constant(uint64_t* a) {
  uint64_t w;
  uint64_t i;

  w = *a;
  i = 0;

  while (i < w) {
    if (aig_known(bv_lit(a, i)) > AIG_TRUE)
      return 0;

    i = i + 1;
  }

  return 1;
}

uint64_t bv_value(uint64_t* a) {
  uint64_t i;
  uint64_t value;

  // assert: a is constant

  i     = *a;
  value = 0;

  while (i > 0) {
    i = i - 1;

    value = value * 2 + aig_known(bv_lit(a, i));
  }

  return value;
}

uint64_t* bv_fresh(uint64_t w) {
  uint64_t* r;
  uint64_t i;

  r = bv_new(w);

  i = 0;

  while (i < w) {
    bv_set(r, i, aig_input());

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t* bv_bool(uint64_t l) {
  uint64_t* r;

  r = bv_new(1);

  bv_set(r, 0, l);

  return bv_intern(r);
}

uint64_t* bv_not(uint64_t* a) {
  uint64_t* r;
  uint64_t w;
  uint64_t i;

  w = *a;
  r = bv_new(w);
  i = 0;

  while (i < w) {
    bv_set(r, i, aig_not(bv_lit(a, i)));

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t* bv_bitwise(uint64_t* a, uint64_t* b, uint64_t op) {
  uint64_t* r;
  uint64_t w;
  uint64_t i;

  // op: 0 and, 1 or, 2 xor

  w = *a;
  r = bv_new(w);
  i = 0;

  while (i < w) {
    if (op == 0)
      bv_set(r, i, aig_and(bv_lit(a, i), bv_lit(b, i)));
    else if (op == 1)
      bv_set(r, i, aig_or(bv_lit(a, i), bv_lit(b, i)));
    else
      bv_set(r, i, aig_xor(bv_lit(a, i), bv_lit(b, i)));

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t* bv_ite(uint64_t c, uint64_t* a, uint64_t* b) {
  uint64_t* r;
  uint64_t w;
  uint64_t i;

  if (c == AIG_TRUE)
    return a;
  else if (c == AIG_FALSE)
    return b;
  else if (a == b)
    return a;

  w = *a;
  r = bv_new(w);
  i = 0;

  while (i < w) {
    bv_set(r, i, aig_mux(c, bv_lit(a, i), bv_lit(b, i)));

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t* bv_add(uint64_t* a, uint64_t* b, uint64_t carry) {
  uint64_t* r;
  uint64_t w;
  uint64_t i;
  uint64_t x;
  uint64_t y;
  uint64_t z;

  // ripple-carry adder, bv_carry is the carry out

  w = *a;
  r = bv_new(w);
  i = 0;

  while (i < w) {
    x = bv_lit(a, i);
    y = bv_lit(b, i);

    if (blast_folds + (x <= AIG_TRUE) + (y <= AIG_TRUE) + (carry <= AIG_TRUE) == 4) {
      z = x + y + carry;

      bv_set(r, i, z % 2);

      carry = z / 2;
    } else {
      z = aig_xor(x, y);

      bv_set(r, i, aig_xor(z, carry));

      carry = aig_or_ands(x, y, z, carry);
    }

    i = i + 1;
  }

  bv_carry = carry;

  return bv_intern(r);
}

uint64_t* bv_sub(uint64_t* a, uint64_t* b) {
  return bv_add(a, bv_not(b), AIG_TRUE);
}

uint64_t* bv_neg(uint64_t* a) {
  return bv_add(bv_not(a), bv_constant(0, *a), AIG_TRUE);
}

uint64_t bv_eq(uint64_t* a, uint64_t* b) {
  uint64_t w;
  uint64_t i;
  uint64_t e;

  if (a == b)
    return AIG_TRUE;

  w = *a;
  e = AIG_TRUE;
  i = 0;

  while (i < w) {
    e = aig_and(e, aig_not(aig_xor(bv_lit(a, i), bv_lit(b, i))));

    if (e == AIG_FALSE)
      return AIG_FALSE;

    i = i + 1;
  }

  return e;
}

uint64_t bv_uge(uint64_t* a, uint64_t* b, uint64_t is_signed) {
  uint64_t w;
  uint64_t i;
  uint64_t x;
  uint64_t y;
  uint64_t z;
  uint64_t l;
  uint64_t carry;

  // a >= b iff a + ~b + 1 carries out; signed by flipping the sign bits

  w = *a;
  i = 0;

  carry = AIG_TRUE;

  // On constants the last unequal pair decides, in reverse at the sign bit.
  if (blast_folds) {
    while (i < w) {
      x = bv_lit(a, i);
      y = bv_lit(b, i);

      if ((x <= AIG_TRUE) + (y <= AIG_TRUE) == 2) {
        if (x != y) {
          carry = x;
          if (is_signed)
            if (i == w - 1)
              carry = y;
        }

        i = i + 1;
      } else
        i = w + 1;
    }

    if (i == w)
      return carry;

    i = 0;
    carry = AIG_TRUE;
  }

  while (i < w) {
    x = bv_lit(a, i);
    y = aig_not(bv_lit(b, i));

    if (is_signed)
      if (i == w - 1) {
        x = aig_not(x);
        y = aig_not(y);
      }

    // in this order, see aig_or_ands
    l = aig_and(x, y);
    z = aig_xor(x, y);

    carry = aig_or(l, aig_and(z, carry));

    i = i + 1;
  }

  return carry;
}

uint64_t* bv_shift(uint64_t* a, uint64_t* s, uint64_t kind) {
  uint64_t w;
  uint64_t* r;
  uint64_t* t;
  uint64_t fill;
  uint64_t stage;
  uint64_t distance;
  uint64_t i;
  uint64_t overflow;

  // barrel shifter, kind: 0 sll, 1 srl, 2 sra; shifting by the width or more
  // leaves only the fill bit

  w = *a;

  if (kind == 2)
    fill = bv_lit(a, w - 1);
  else
    fill = AIG_FALSE;

  r = a;

  stage    = 0;
  distance = 1;

  while (distance < w) {
    if (bv_lit(s, stage) != AIG_FALSE) {
      t = bv_new(w);

      i = 0;

      while (i < w) {
        if (kind == 0) {
          if (i >= distance)
            bv_set(t, i, aig_mux(bv_lit(s, stage), bv_lit(r, i - distance), bv_lit(r, i)));
          else
            bv_set(t, i, aig_mux(bv_lit(s, stage), fill, bv_lit(r, i)));
        } else if (i + distance < w)
          bv_set(t, i, aig_mux(bv_lit(s, stage), bv_lit(r, i + distance), bv_lit(r, i)));
        else
          bv_set(t, i, aig_mux(bv_lit(s, stage), fill, bv_lit(r, i)));

        i = i + 1;
      }

      r = bv_intern(t);
    }

    stage    = stage + 1;
    distance = distance * 2;
  }

  overflow = AIG_FALSE;

  while (stage < w) {
    overflow = aig_or(overflow, bv_lit(s, stage));

    stage = stage + 1;
  }

  if (overflow != AIG_FALSE) {
    t = bv_new(w);

    i = 0;

    while (i < w) {
      bv_set(t, i, aig_mux(overflow, fill, bv_lit(r, i)));

      i = i + 1;
    }

    r = bv_intern(t);
  }

  return r;
}

uint64_t* bv_mul(uint64_t* a, uint64_t* b) {
  uint64_t w;
  uint64_t* r;
  uint64_t* t;
  uint64_t i;
  uint64_t j;

  // shift and add

  w = *a;

  r = bv_constant(0, w);

  i = 0;

  while (i < w) {
    if (bv_lit(b, i) != AIG_FALSE) {
      t = bv_new(w);

      j = 0;

      while (j < w) {
        if (j < i)
          bv_set(t, j, AIG_FALSE);
        else
          bv_set(t, j, aig_and(bv_lit(a, j - i), bv_lit(b, i)));

        j = j + 1;
      }

      t = bv_intern(t);

      r = bv_add(r, t, AIG_FALSE);
    }

    i = i + 1;
  }

  return r;
}

uint64_t* bv_udivrem(uint64_t* a, uint64_t* b, uint64_t remainder) {
  uint64_t w;
  uint64_t* q;
  uint64_t* r;
  uint64_t* s;
  uint64_t* d;
  uint64_t top;
  uint64_t ge;
  uint64_t i;
  uint64_t j;

  // restoring division; dividing by zero gives all ones and the dividend
  // as remainder, as BTOR2 defines it

  w = *a;

  q = bv_new(w);

  r = bv_constant(0, w);

  i = w;

  while (i > 0) {
    i = i - 1;

    // shift the remainder left by one, the bit shifted out is top

    top = bv_lit(r, w - 1);

    s = bv_new(w);

    bv_set(s, 0, bv_lit(a, i));

    j = 1;

    while (j < w) {
      bv_set(s, j, bv_lit(r, j - 1));

      j = j + 1;
    }

    s = bv_intern(s);

    d = bv_sub(s, b);

    ge = aig_or(top, bv_carry);

    bv_set(q, i, ge);

    r = bv_ite(ge, d, s);
  }

  q = bv_intern(q);

  if (remainder)
    return r;
  else
    return q;
}

uint64_t* bv_sdivrem(uint64_t* a, uint64_t* b, uint64_t remainder) {
  uint64_t w;
  uint64_t sa;
  uint64_t sb;
  uint64_t* r;

  // signed through absolute values; the remainder has the sign of the dividend

  w = *a;

  sa = bv_lit(a, w - 1);
  sb = bv_lit(b, w - 1);

  // the dividend first, see aig_or_ands
  r = bv_ite(sa, bv_neg(a), a);
  r = bv_udivrem(r, bv_ite(sb, bv_neg(b), b), remainder);

  if (remainder)
    return bv_ite(sa, bv_neg(r), r);
  else
    return bv_ite(aig_xor(sa, sb), bv_neg(r), r);
}

uint64_t* bv_ext(uint64_t* a, uint64_t extra, uint64_t is_signed) {
  uint64_t w;
  uint64_t* r;
  uint64_t i;

  w = *a;
  r = bv_new(w + extra);
  i = 0;

  while (i < w + extra) {
    if (i < w)
      bv_set(r, i, bv_lit(a, i));
    else if (is_signed)
      bv_set(r, i, bv_lit(a, w - 1));
    else
      bv_set(r, i, AIG_FALSE);

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t* bv_slice(uint64_t* a, uint64_t u, uint64_t l) {
  uint64_t* r;
  uint64_t i;

  r = bv_new(u - l + 1);
  i = l;

  while (i <= u) {
    bv_set(r, i - l, bv_lit(a, i));

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t* bv_concat(uint64_t* a, uint64_t* b) {
  uint64_t wa;
  uint64_t wb;
  uint64_t* r;
  uint64_t i;

  // a is the upper part, b the lower

  wa = *a;
  wb = *b;

  r = bv_new(wa + wb);
  i = 0;

  while (i < wa + wb) {
    if (i < wb)
      bv_set(r, i, bv_lit(b, i));
    else
      bv_set(r, i, bv_lit(a, i - wb));

    i = i + 1;
  }

  return bv_intern(r);
}

// what an operation undoes is found by structure, not by the solver:
// (x + v) - v, (x - v) + v, and (x ^ v) ^ v are x, constants added in
// a row add up; this is what makes a step followed by its inverse
// collapse where the model is reversible by construction

void undo_record(uint64_t* result, uint64_t kind, uint64_t* a, uint64_t* b) {
  uint64_t* old_results;
  uint64_t* old_kinds;
  uint64_t* old_lefts;
  uint64_t* old_rights;
  uint64_t old_size;
  uint64_t i;
  uint64_t h;

  if (2 * undo_count >= undo_size) {
    old_results = undo_results;
    old_kinds   = undo_kinds;
    old_lefts   = undo_lefts;
    old_rights  = undo_rights;
    old_size    = undo_size;

    if (undo_size == 0)
      undo_size = 65536;
    else
      undo_size = 2 * undo_size;

    undo_results = zmalloc(undo_size * sizeof(uint64_t));
    undo_kinds   = zmalloc(undo_size * sizeof(uint64_t));
    undo_lefts   = zmalloc(undo_size * sizeof(uint64_t));
    undo_rights  = zmalloc(undo_size * sizeof(uint64_t));

    undo_count = 0;

    i = 0;

    while (i < old_size) {
      if (*(old_results + i) != 0)
        undo_record((uint64_t*) *(old_results + i), *(old_kinds + i), (uint64_t*) *(old_lefts + i), (uint64_t*) *(old_rights + i));

      i = i + 1;
    }
  }

  h = (((uint64_t) result * 6364136223846793005) / 65536) % undo_size;

  while (*(undo_results + h) != 0) {
    if (*(undo_results + h) == (uint64_t) result)
      // keep the first way the result was made
      return;

    h = h + 1;

    if (h == undo_size)
      h = 0;
  }

  *(undo_results + h) = (uint64_t) result;
  *(undo_kinds + h)   = kind;
  *(undo_lefts + h)   = (uint64_t) a;
  *(undo_rights + h)  = (uint64_t) b;

  undo_count = undo_count + 1;
}

uint64_t undo_find(uint64_t* result) {
  uint64_t h;

  // index of the record of result plus one, or 0

  if (undo_size == 0)
    return 0;

  h = (((uint64_t) result * 6364136223846793005) / 65536) % undo_size;

  while (*(undo_results + h) != 0) {
    if (*(undo_results + h) == (uint64_t) result)
      return h + 1;

    h = h + 1;

    if (h == undo_size)
      h = 0;
  }

  return 0;
}

uint64_t* bv_add_normal(uint64_t* a, uint64_t* b) {
  uint64_t* r;
  uint64_t h;
  uint64_t c;

  if (blast_cancels == 0)
    // as it is, without looking for what cancels
    return bv_add(a, b, AIG_FALSE);

  // the constant, if any, is b

  if (bv_is_constant(a)) {
    r = a;
    a = b;
    b = r;
  }

  if (bv_is_constant(b)) {
    if (bv_is_constant(a))
      return bv_add(a, b, AIG_FALSE);

    c = bv_value(b);

    if (c == 0)
      return a;

    h = undo_find(a);

    if (h != 0)
      if (*(undo_kinds + h - 1) == UNDO_ADD)
        if (bv_is_constant((uint64_t*) *(undo_rights + h - 1))) {
          // (u + c0) + c is u + (c0 + c)

          b = bv_constant(bv_value((uint64_t*) *(undo_rights + h - 1)) + c, *a);

          a = (uint64_t*) *(undo_lefts + h - 1);

          if (bv_value(b) == 0)
            return a;
        }
  } else {
    h = undo_find(a);

    if (h != 0)
      if (*(undo_kinds + h - 1) == UNDO_SUB)
        if (*(undo_rights + h - 1) == (uint64_t) b)
          // (u - b) + b
          return (uint64_t*) *(undo_lefts + h - 1);

    h = undo_find(b);

    if (h != 0)
      if (*(undo_kinds + h - 1) == UNDO_SUB)
        if (*(undo_rights + h - 1) == (uint64_t) a)
          // a + (u - a)
          return (uint64_t*) *(undo_lefts + h - 1);
  }

  r = bv_add(a, b, AIG_FALSE);

  undo_record(r, UNDO_ADD, a, b);

  return r;
}

uint64_t* bv_sub_normal(uint64_t* a, uint64_t* b) {
  uint64_t* r;
  uint64_t h;

  if (blast_cancels == 0)
    // as it is, without looking for what cancels
    return bv_sub(a, b);

  if (bv_is_constant(b))
    if (not(bv_is_constant(a)))
      // subtracting a constant is adding its negation
      return bv_add_normal(a, bv_constant(0 - bv_value(b), *a));

  h = undo_find(a);

  if (h != 0)
    if (*(undo_kinds + h - 1) == UNDO_ADD) {
      if (*(undo_rights + h - 1) == (uint64_t) b)
        // (u + b) - b
        return (uint64_t*) *(undo_lefts + h - 1);
      else if (*(undo_lefts + h - 1) == (uint64_t) b)
        // (b + w) - b
        return (uint64_t*) *(undo_rights + h - 1);
    }

  r = bv_sub(a, b);

  undo_record(r, UNDO_SUB, a, b);

  return r;
}

uint64_t* bv_xor_normal(uint64_t* a, uint64_t* b) {
  uint64_t* r;
  uint64_t h;

  if (blast_cancels == 0)
    // as it is, without looking for what cancels
    return bv_bitwise(a, b, 2);

  h = undo_find(a);

  if (h != 0)
    if (*(undo_kinds + h - 1) == UNDO_XOR) {
      if (*(undo_rights + h - 1) == (uint64_t) b)
        // (u ^ b) ^ b
        return (uint64_t*) *(undo_lefts + h - 1);
      else if (*(undo_lefts + h - 1) == (uint64_t) b)
        return (uint64_t*) *(undo_rights + h - 1);
    }

  h = undo_find(b);

  if (h != 0)
    if (*(undo_kinds + h - 1) == UNDO_XOR) {
      if (*(undo_rights + h - 1) == (uint64_t) a)
        // a ^ (u ^ a)
        return (uint64_t*) *(undo_lefts + h - 1);
      else if (*(undo_lefts + h - 1) == (uint64_t) a)
        return (uint64_t*) *(undo_rights + h - 1);
    }

  r = bv_bitwise(a, b, 2);

  undo_record(r, UNDO_XOR, a, b);

  return r;
}

uint64_t bv_eq_normal(uint64_t* a, uint64_t* b) {
  uint64_t h;
  uint64_t c;
  uint64_t d;

  // u + c and u + d are equal iff c and d are

  c = 0;
  d = 0;

  h = undo_find(a);

  if (h != 0)
    if (*(undo_kinds + h - 1) == UNDO_ADD)
      if (bv_is_constant((uint64_t*) *(undo_rights + h - 1))) {
        c = bv_value((uint64_t*) *(undo_rights + h - 1));

        a = (uint64_t*) *(undo_lefts + h - 1);
      }

  h = undo_find(b);

  if (h != 0)
    if (*(undo_kinds + h - 1) == UNDO_ADD)
      if (bv_is_constant((uint64_t*) *(undo_rights + h - 1))) {
        d = bv_value((uint64_t*) *(undo_rights + h - 1));

        b = (uint64_t*) *(undo_lefts + h - 1);
      }

  if (a == b) {
    if (c == d)
      return AIG_TRUE;
    else
      return AIG_FALSE;
  }

  if (c == d)
    return bv_eq(a, b);

  // the sums as they were

  if (c != 0)
    a = bv_add_normal(a, bv_constant(c, *a));

  if (d != 0)
    b = bv_add_normal(b, bv_constant(d, *b));

  return bv_eq(a, b);
}

// -----------------------------------------------------------------
// ---------------------------- ARRAYS -----------------------------
// -----------------------------------------------------------------

// an array value is a base, the array a state holds initially, or a
// write on top of an array, or a choice between two arrays; reads
// eliminate writes and choices, which is finite since k is bounded

void init_arrays() {
  arr_capacity = 65536;

  arr_kind = zmalloc(arr_capacity * sizeof(uint64_t));
  arr_x    = zmalloc(arr_capacity * sizeof(uint64_t));
  arr_y    = zmalloc(arr_capacity * sizeof(uint64_t));
  arr_z    = zmalloc(arr_capacity * sizeof(uint64_t));
  arr_iw   = zmalloc(arr_capacity * sizeof(uint64_t));
  arr_ew   = zmalloc(arr_capacity * sizeof(uint64_t));

  arr_below    = zmalloc(arr_capacity * sizeof(uint64_t));
  arr_constant = zmalloc(arr_capacity * sizeof(uint64_t));

  arr_count = 1;

  memo_size = 131072;

  memo_array = zmalloc(memo_size * sizeof(uint64_t));
  memo_index = zmalloc(memo_size * sizeof(uint64_t));
  memo_value = zmalloc(memo_size * sizeof(uint64_t));

  skip_size  = 131072;
  skip_count = 0;

  skip_array = zmalloc(skip_size * sizeof(uint64_t));
  skip_index = zmalloc(skip_size * sizeof(uint64_t));
  skip_value = zmalloc(skip_size * sizeof(uint64_t));

  written_size  = 131072;
  written_count = 0;

  written_keys = zmalloc(written_size * sizeof(uint64_t));
}

uint64_t arr_new(uint64_t kind, uint64_t x, uint64_t y, uint64_t z, uint64_t iw, uint64_t ew) {
  if (arr_count == arr_capacity) {
    arr_kind = grow_words(arr_kind, arr_capacity, 2 * arr_capacity);
    arr_x    = grow_words(arr_x, arr_capacity, 2 * arr_capacity);
    arr_y    = grow_words(arr_y, arr_capacity, 2 * arr_capacity);
    arr_z    = grow_words(arr_z, arr_capacity, 2 * arr_capacity);
    arr_iw   = grow_words(arr_iw, arr_capacity, 2 * arr_capacity);
    arr_ew   = grow_words(arr_ew, arr_capacity, 2 * arr_capacity);

    arr_below    = grow_words(arr_below, arr_capacity, 2 * arr_capacity);
    arr_constant = grow_words(arr_constant, arr_capacity, 2 * arr_capacity);

    arr_capacity = 2 * arr_capacity;
  }

  *(arr_kind + arr_count) = kind;
  *(arr_x + arr_count)    = x;
  *(arr_y + arr_count)    = y;
  *(arr_z + arr_count)    = z;
  *(arr_iw + arr_count)   = iw;
  *(arr_ew + arr_count)   = ew;

  arr_count = arr_count + 1;

  return arr_count - 1;
}

uint64_t arr_base(uint64_t* state_nid, uint64_t symbolic) {
  uint64_t iw;
  uint64_t* elements;

  // x: the state, y: 1 if its elements are free, z: the free elements, allocated on demand

  iw = eval_array_size(get_sid(state_nid));

  elements = (uint64_t*) 0;

  if (symbolic) {
    if (iw > 24) {
      printf("%s: symbolic array %s with %lu-bit addresses is too large\n", selfie_name, (char*) get_arg1(state_nid), iw);

      exit(EXITCODE_OUTOFVIRTUALMEMORY);
    }

    elements = zmalloc(two_to_the_power_of(iw) * sizeof(uint64_t));
  }

  return arr_new(ARR_BASE, (uint64_t) state_nid, symbolic, (uint64_t) elements, iw, eval_element_size(get_sid(state_nid)));
}

uint64_t* arr_probe(uint64_t a, uint64_t* index) {
  uint64_t h;

  // what a read of a at index is known to return without evaluating
  // anything: the value of a write at that index, or a read done before

  if (*(arr_kind + a) == ARR_WRITE)
    if (*(arr_y + a) == (uint64_t) index)
      return (uint64_t*) *(arr_z + a);

  h = memo_hash(a, index);

  while (*(memo_array + h) != 0) {
    if (*(memo_array + h) == a)
      if (*(memo_index + h) == (uint64_t) index)
        return (uint64_t*) *(memo_value + h);

    h = h + 1;

    if (h == memo_size)
      h = 0;
  }

  return (uint64_t*) 0;
}

uint64_t arr_write(uint64_t a, uint64_t* index, uint64_t* value) {
  uint64_t w;

  // a write to the index of the write below replaces that write

  if (*(arr_kind + a) == ARR_WRITE)
    if (*(arr_y + a) == (uint64_t) index)
      a = *(arr_x + a);

  // writing back what is there changes nothing

  if (arr_probe(a, index) == value)
    return a;

  w = arr_new(ARR_WRITE, a, (uint64_t) index, (uint64_t) value, *(arr_iw + a), *(arr_ew + a));

  // below a write, the first array that is not a write at a constant index

  if (is_constant_write(a))
    *(arr_below + w) = *(arr_below + a);
  else
    *(arr_below + w) = a;

  if (bv_is_constant(index)) {
    *(arr_constant + w) = 1;

    written_put((uint64_t) index);
  }

  return w;
}

uint64_t arr_ite(uint64_t c, uint64_t a, uint64_t b) {
  if (c == AIG_TRUE)
    return a;
  else if (c == AIG_FALSE)
    return b;
  else if (a == b)
    return a;

  return arr_new(ARR_ITE, c, a, b, *(arr_iw + a), *(arr_ew + a));
}

uint64_t* arr_element(uint64_t a, uint64_t index) {
  uint64_t* elements;
  uint64_t* element;

  // element of a base: free bits, allocated on first use, or the state's value;
  // a base with y == 2 is an array of values that is no state, z are its values

  if (*(arr_y + a) == 2)
    return bv_constant(*((uint64_t*) *(arr_z + a) + index), *(arr_ew + a));

  if (*(arr_y + a)) {
    elements = (uint64_t*) *(arr_z + a);

    element = (uint64_t*) *(elements + index);

    if (element == (uint64_t*) 0) {
      element = declared_bits((uint64_t*) *(arr_x + a), index, *(arr_ew + a));

      *(elements + index) = (uint64_t) element;
    }

    return element;
  } else
    return bv_constant(read_array_raw((uint64_t*) *(arr_x + a), index), *(arr_ew + a));
}

uint64_t* arr_base_read(uint64_t a, uint64_t* index, uint64_t bit, uint64_t prefix) {
  uint64_t l;

  // multiplexer tree over the index bits that are not constant

  if (bit == 0)
    return arr_element(a, prefix);

  l = bv_lit(index, bit - 1);

  if (l == AIG_FALSE)
    return arr_base_read(a, index, bit - 1, prefix * 2);
  else if (l == AIG_TRUE)
    return arr_base_read(a, index, bit - 1, prefix * 2 + 1);
  else
    return bv_ite(l,
      arr_base_read(a, index, bit - 1, prefix * 2 + 1),
      arr_base_read(a, index, bit - 1, prefix * 2));
}

uint64_t memo_hash(uint64_t a, uint64_t* index) {
  return ((a * 6364136223846793005 + (uint64_t) index * 1442695040888963407) / 65536) % memo_size;
}

uint64_t skip_hash(uint64_t a, uint64_t* index) {
  return ((a * 6364136223846793005 + (uint64_t) index * 1442695040888963407) / 65536) % skip_size;
}

void skip_put(uint64_t a, uint64_t* index, uint64_t b) {
  uint64_t h;

  h = skip_hash(a, index);

  while (*(skip_array + h) != 0) {
    h = h + 1;

    if (h == skip_size)
      h = 0;
  }

  *(skip_array + h) = a;
  *(skip_index + h) = (uint64_t) index;
  *(skip_value + h) = b;
}

void skip_rehash() {
  uint64_t* old_array;
  uint64_t* old_index;
  uint64_t* old_value;
  uint64_t old_size;
  uint64_t i;

  old_array = skip_array;
  old_index = skip_index;
  old_value = skip_value;
  old_size  = skip_size;

  skip_size = 2 * skip_size;

  skip_array = zmalloc(skip_size * sizeof(uint64_t));
  skip_index = zmalloc(skip_size * sizeof(uint64_t));
  skip_value = zmalloc(skip_size * sizeof(uint64_t));

  i = 0;

  while (i < old_size) {
    if (*(old_array + i) != 0)
      skip_put(*(old_array + i), (uint64_t*) *(old_index + i), *(old_value + i));

    i = i + 1;
  }
}

uint64_t is_constant_write(uint64_t a) {
  if (*(arr_kind + a) == ARR_WRITE)
    return *(arr_constant + a);
  else
    return 0;
}

uint64_t written_hash(uint64_t key) {
  return ((key * 6364136223846793005) / 65536) % written_size;
}

uint64_t written_find(uint64_t key) {
  uint64_t h;

  h = written_hash(key);

  while (*(written_keys + h) != 0) {
    if (*(written_keys + h) == key)
      return 1;

    h = h + 1;

    if (h == written_size)
      h = 0;
  }

  return 0;
}

void written_insert(uint64_t key) {
  uint64_t h;

  h = written_hash(key);

  while (*(written_keys + h) != 0) {
    h = h + 1;

    if (h == written_size)
      h = 0;
  }

  *(written_keys + h) = key;
}

void written_put(uint64_t key) {
  uint64_t* old_keys;
  uint64_t old_size;
  uint64_t i;

  // the set of the constant indices ever written, on any path

  if (written_find(key))
    return;

  written_insert(key);

  written_count = written_count + 1;

  if (2 * written_count > written_size) {
    old_keys = written_keys;
    old_size = written_size;

    written_size = 2 * written_size;

    written_keys = zmalloc(written_size * sizeof(uint64_t));

    i = 0;

    while (i < old_size) {
      if (*(old_keys + i) != 0)
        written_insert(*(old_keys + i));

      i = i + 1;
    }
  }
}

uint64_t skip_writes(uint64_t a, uint64_t* index) {
  uint64_t from;
  uint64_t h;
  uint64_t going;

  // a read at a constant index goes back over the writes at other constant
  // indices; where it arrives does not depend on the path, so it is
  // remembered, and a read goes back only over the writes since the read
  // before at its index

  if (written_find((uint64_t) index) == 0) {
    // no write at the index, on any path: all writes at constant indices
    // are gone back over at once

    if (is_constant_write(a))
      return *(arr_below + a);
    else
      return a;
  }

  from  = a;
  going = 1;

  while (going) {
    if (*(arr_kind + a) == ARR_WRITE) {
      if (*(arr_y + a) == (uint64_t) index)
        going = 0;
      else if (*(arr_constant + a)) {
        h = skip_hash(a, index);

        while (*(skip_array + h) != 0) {
          if (*(skip_array + h) == a)
            if (*(skip_index + h) == (uint64_t) index) {
              a = *(skip_value + h);

              going = 0;

              h = skip_size - 1;
            }

          h = h + 1;

          if (h == skip_size)
            h = 0;
        }

        if (going)
          a = *(arr_x + a);
      } else
        going = 0;
    } else
      going = 0;
  }

  if (a != from) {
    skip_put(from, index, a);

    skip_count = skip_count + 1;

    if (2 * skip_count > skip_size)
      skip_rehash();
  }

  return a;
}

void memo_rehash() {
  uint64_t* old_array;
  uint64_t* old_index;
  uint64_t* old_value;
  uint64_t old_size;
  uint64_t i;
  uint64_t h;

  old_array = memo_array;
  old_index = memo_index;
  old_value = memo_value;
  old_size  = memo_size;

  memo_size = 2 * memo_size;

  memo_array = zmalloc(memo_size * sizeof(uint64_t));
  memo_index = zmalloc(memo_size * sizeof(uint64_t));
  memo_value = zmalloc(memo_size * sizeof(uint64_t));

  i = 0;

  while (i < old_size) {
    if (*(old_array + i) != 0) {
      h = memo_hash(*(old_array + i), (uint64_t*) *(old_index + i));

      while (*(memo_array + h) != 0) {
        h = h + 1;

        if (h == memo_size)
          h = 0;
      }

      *(memo_array + h) = *(old_array + i);
      *(memo_index + h) = *(old_index + i);
      *(memo_value + h) = *(old_value + i);
    }

    i = i + 1;
  }
}

void log_read(uint64_t a, uint64_t index) {
  uint64_t i;

  if (a == 0) {
    // a bit-vector state: once for the next value that is being evaluated
    i = read_first;

    while (i < number_of_reads) {
      if (*(read_log + 2 * i) == 0)
        if (*(read_log + 2 * i + 1) == index)
          return;

      i = i + 1;
    }
  }

  if (number_of_reads < READ_LOG) {
    *(read_log + 2 * number_of_reads)     = a;
    *(read_log + 2 * number_of_reads + 1) = index;

    number_of_reads = number_of_reads + 1;
  }
}

void forget_reads(uint64_t nid) {
  uint64_t i;
  uint64_t kept;

  // a state whose next value is the state itself was looked at and not
  // read: its reads for that next value are taken out of the log again

  kept = read_first;

  i = read_first;

  while (i < number_of_reads) {
    if (or(*(read_log + 2 * i) != 0, *(read_log + 2 * i + 1) != nid)) {
      *(read_log + 2 * kept)     = *(read_log + 2 * i);
      *(read_log + 2 * kept + 1) = *(read_log + 2 * i + 1);

      kept = kept + 1;
    }

    i = i + 1;
  }

  number_of_reads = kept;
}

uint64_t* arr_read(uint64_t a, uint64_t* index) {
  uint64_t h;
  uint64_t e;
  uint64_t* r;

  if (logging_reads)
    log_read(a, (uint64_t) index);

  // writes at other constant indices are skipped

  if (bv_is_constant(index))
    a = skip_writes(a, index);

  if (*(arr_kind + a) == ARR_WRITE)
    if (*(arr_y + a) == (uint64_t) index)
      return (uint64_t*) *(arr_z + a);

  h = memo_hash(a, index);

  while (*(memo_array + h) != 0) {
    if (*(memo_array + h) == a)
      if (*(memo_index + h) == (uint64_t) index)
        if (or(not(deciding), *(arr_kind + a) == ARR_BASE))
          return (uint64_t*) *(memo_value + h);

    h = h + 1;

    if (h == memo_size)
      h = 0;
  }

  if (*(arr_kind + a) == ARR_BASE)
    r = arr_base_read(a, index, *(arr_iw + a), 0);
  else if (*(arr_kind + a) == ARR_WRITE) {
    e = decide(bv_eq_normal(index, (uint64_t*) *(arr_y + a)));

    if (e == AIG_TRUE)
      r = (uint64_t*) *(arr_z + a);
    else if (e == AIG_FALSE)
      r = arr_read(*(arr_x + a), index);
    else
      r = bv_ite(e, (uint64_t*) *(arr_z + a), arr_read(*(arr_x + a), index));
  } else {
    e = decide(*(arr_x + a));

    if (e == AIG_TRUE)
      r = arr_read(*(arr_y + a), index);
    else if (e == AIG_FALSE)
      r = arr_read(*(arr_z + a), index);
    else {
      // one side first, see aig_or_ands
      r = arr_read(*(arr_y + a), index);
      r = bv_ite(e, r, arr_read(*(arr_z + a), index));
    }
  }

  // on a path only reads of bases are independent of the path

  if (deciding)
    if (*(arr_kind + a) != ARR_BASE)
      return r;

  // the table may have been rehashed by nested reads

  h = memo_hash(a, index);

  while (*(memo_array + h) != 0) {
    h = h + 1;

    if (h == memo_size)
      h = 0;
  }

  *(memo_array + h) = a;
  *(memo_index + h) = (uint64_t) index;
  *(memo_value + h) = (uint64_t) r;

  memo_count = memo_count + 1;

  if (2 * memo_count > memo_size)
    memo_rehash();

  return r;
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ----------------------------- COUNT -----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t* new_count(uint64_t value) {
  uint64_t* count;

  count = smalloc(COUNT_SIZE * sizeof(uint64_t));

  *count       = value;
  *(count + 1) = 0;
  *(count + 2) = 1;

  count_normalize(count);

  return count;
}

uint64_t count_mantissa(uint64_t* count) { return *count; }
uint64_t count_exponent(uint64_t* count) { return *(count + 1); }
uint64_t count_is_exact(uint64_t* count) { return *(count + 2); }

void count_normalize(uint64_t* count) {
  // the mantissa is odd, or the count is zero with exponent zero

  if (*count == 0) {
    *(count + 1) = 0;

    return;
  }

  while (*count % 2 == 0) {
    *count       = *count / 2;
    *(count + 1) = *(count + 1) + 1;
  }
}

void count_add(uint64_t* count, uint64_t* addend) {
  uint64_t m;
  uint64_t e;
  uint64_t n;
  uint64_t f;

  // count = count + addend: the sum of the counts of two halves

  if (count_is_exact(addend) == 0)
    *(count + 2) = 0;

  if (count_mantissa(addend) == 0)
    return;

  if (count_mantissa(count) == 0) {
    *count       = count_mantissa(addend);
    *(count + 1) = count_exponent(addend);

    return;
  }

  // m * 2^e is the summand with the smaller exponent

  if (count_exponent(count) <= count_exponent(addend)) {
    m = count_mantissa(count);
    e = count_exponent(count);
    n = count_mantissa(addend);
    f = count_exponent(addend);
  } else {
    m = count_mantissa(addend);
    e = count_exponent(addend);
    n = count_mantissa(count);
    f = count_exponent(count);
  }

  // n * 2^f becomes n * 2^(f - e) * 2^e as far as that fits

  while (f > e) {
    if (n >= two_to_the_power_of(SIZEOFUINT64INBITS - 1)) {
      // it does not: the smaller summand loses its lowest bits instead,
      // and the sum is a lower bound; once they are all lost, it is zero
      // at any exponent
      while (f > e) {
        if (m == 0)
          e = f;
        else {
          if (m % 2 == 1)
            *(count + 2) = 0;

          m = m / 2;
          e = e + 1;
        }
      }
    } else {
      n = n * 2;
      f = f - 1;
    }
  }

  if (m + n < m) {
    // the sum does not fit: halved, it does, and loses its lowest bit
    if ((m % 2 + n % 2) % 2 == 1)
      *(count + 2) = 0;

    *count       = m / 2 + n / 2 + (m % 2 + n % 2) / 2;
    *(count + 1) = e + 1;
  } else {
    *count       = m + n;
    *(count + 1) = e;
  }

  count_normalize(count);
}

uint64_t entropy_in_hundredths(uint64_t* count) {
  uint64_t m;
  uint64_t p;
  uint64_t x;
  uint64_t fraction;
  uint64_t i;

  // the binary logarithm of a count that is not zero, times 100, rounded
  // down: the exponent plus the logarithm of the mantissa, whose bits
  // after the point come from squaring the mantissa scaled to [1,2)

  // p is the position of the highest bit of the mantissa

  m = count_mantissa(count);

  p = 0;

  while (m > 1) {
    m = m / 2;

    p = p + 1;
  }

  m = count_mantissa(count);

  // x = m / 2^p * 2^31, in [2^31, 2^32)

  if (p >= 31)
    x = m / two_to_the_power_of(p - 31);
  else
    x = m * two_to_the_power_of(31 - p);

  fraction = 0;

  i = 0;

  while (i < ENTROPY_FRACTION_BITS) {
    x = x * x / two_to_the_power_of(31);

    fraction = fraction * 2;

    if (x >= two_to_the_power_of(32)) {
      x = x / 2;

      fraction = fraction + 1;
    }

    i = i + 1;
  }

  return (count_exponent(count) + p) * 100 + fraction * 100 / two_to_the_power_of(ENTROPY_FRACTION_BITS);
}

void print_count(uint64_t* count) {
  if (count_is_exact(count) == 0) {
    // a lower bound, as a power of two
    if (count_mantissa(count) == 0)
      printf("at least 0");
    else {
      printf("at least 2^");
      print_entropy(count);
    }

    return;
  }

  if (count_exponent(count) == 0)
    printf("%lu", count_mantissa(count));
  else if (count_exponent(count) + log_two(count_mantissa(count)) < SIZEOFUINT64INBITS - 1)
    printf("%lu", count_mantissa(count) * two_to_the_power_of(count_exponent(count)));
  else if (count_mantissa(count) == 1)
    printf("2^%lu", count_exponent(count));
  else
    printf("%lu * 2^%lu", count_mantissa(count), count_exponent(count));
}

void print_entropy(uint64_t* count) {
  uint64_t h;

  // entropy in bits with two digits after the point

  if (count_mantissa(count) == 0) {
    printf("none");

    return;
  }

  h = entropy_in_hundredths(count);

  printf("%lu.", h / 100);

  if (h % 100 < 10)
    printf("0");

  printf("%lu", h % 100);
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ----------------------------- WORLDS ----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

void declare_over(char* symbol, uint64_t index, uint64_t bits) {
  if (over_symbols == (uint64_t*) 0) {
    over_symbols = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
    over_states  = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
    over_indices = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
    over_bits    = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
  }

  if (number_of_overs >= MAX_DECLARATIONS) {
    printf("%s: more than %lu elements counted over\n", selfie_name, MAX_DECLARATIONS);

    exit(EXITCODE_BADARGUMENTS);
  }

  *(over_symbols + number_of_overs) = (uint64_t) symbol;
  *(over_indices + number_of_overs) = index;
  *(over_bits + number_of_overs)    = bits;

  number_of_overs = number_of_overs + 1;
}

void declare_fixed(char* symbol, uint64_t index, uint64_t value) {
  if (fixed_symbols == (uint64_t*) 0) {
    fixed_symbols = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
    fixed_states  = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
    fixed_indices = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
    fixed_values  = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
  }

  if (number_of_fixed >= MAX_DECLARATIONS) {
    printf("%s: more than %lu elements fixed\n", selfie_name, MAX_DECLARATIONS);

    exit(EXITCODE_BADARGUMENTS);
  }

  *(fixed_symbols + number_of_fixed) = (uint64_t) symbol;
  *(fixed_indices + number_of_fixed) = index;
  *(fixed_values + number_of_fixed)  = value;

  number_of_fixed = number_of_fixed + 1;
}

void declare_zero(char* symbol) {
  if (zero_symbols == (uint64_t*) 0) {
    zero_symbols = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
    zero_states  = smalloc(MAX_DECLARATIONS * sizeof(uint64_t));
  }

  if (number_of_zeros >= MAX_DECLARATIONS) {
    printf("%s: more than %lu states zeroed\n", selfie_name, MAX_DECLARATIONS);

    exit(EXITCODE_BADARGUMENTS);
  }

  *(zero_symbols + number_of_zeros) = (uint64_t) symbol;

  number_of_zeros = number_of_zeros + 1;
}

uint64_t* state_of_declaration(char* symbol) {
  uint64_t* state_nid;

  state_nid = find_state(symbol);

  if (state_nid == UNUSED) {
    printf("%s: no state %s in %s\n", selfie_name, symbol, model_name);

    exit(EXITCODE_BADARGUMENTS);
  }

  if (*(uninitialized_states + get_nid(state_nid)) == 0) {
    // an initialized or loaded state has no open bits
    printf("%s: state %s in %s is not open\n", selfie_name, symbol, model_name);

    exit(EXITCODE_BADARGUMENTS);
  }

  return state_nid;
}

uint64_t bits_of_state(uint64_t* state_nid) {
  // the number of bits of a bit vector, or of an element of an array

  if (is_bitvector(get_sid(state_nid)))
    return eval_bitvec_size(get_sid(state_nid));
  else
    return array_element_size(state_nid);
}

uint64_t elements_of_state(uint64_t* state_nid) {
  if (is_bitvector(get_sid(state_nid)))
    return 1;
  else
    return array_elements(state_nid);
}

uint64_t has_next(uint64_t* state_nid) {
  uint64_t i;

  i = 0;

  while (i < number_of_next_lines) {
    if (get_arg1((uint64_t*) *(next_lines + i)) == state_nid)
      return 1;

    i = i + 1;
  }

  return 0;
}

void check_declarations() {
  uint64_t i;
  uint64_t j;
  uint64_t* state_nid;
  uint64_t declared;
  uint64_t covered;

  // binds the declarations to the states of the model, and refuses the
  // model if a state is open that is neither zeroed nor counted over in
  // all bits of all its elements

  bits_over = 0;

  i = 0;

  while (i < number_of_overs) {
    state_nid = state_of_declaration((char*) *(over_symbols + i));

    if (*(over_indices + i) >= elements_of_state(state_nid)) {
      printf("%s: state %s in %s has no element %lu\n", selfie_name, (char*) *(over_symbols + i), model_name, *(over_indices + i));

      exit(EXITCODE_BADARGUMENTS);
    }

    if (*(over_bits + i) > bits_of_state(state_nid)) {
      printf("%s: state %s in %s has %lu and not %lu bits\n", selfie_name, (char*) *(over_symbols + i), model_name, bits_of_state(state_nid), *(over_bits + i));

      exit(EXITCODE_BADARGUMENTS);
    }

    j = 0;

    while (j < i) {
      if (*(over_states + j) == (uint64_t) state_nid)
        if (*(over_indices + j) == *(over_indices + i)) {
          printf("%s: element %lu of state %s is counted over twice\n", selfie_name, *(over_indices + i), (char*) *(over_symbols + i));

          exit(EXITCODE_BADARGUMENTS);
        }

      j = j + 1;
    }

    *(over_states + i) = (uint64_t) state_nid;

    bits_over = bits_over + *(over_bits + i);

    i = i + 1;
  }

  i = 0;

  while (i < number_of_fixed) {
    state_nid = state_of_declaration((char*) *(fixed_symbols + i));

    if (*(fixed_indices + i) >= elements_of_state(state_nid)) {
      printf("%s: state %s in %s has no element %lu\n", selfie_name, (char*) *(fixed_symbols + i), model_name, *(fixed_indices + i));

      exit(EXITCODE_BADARGUMENTS);
    }

    *(fixed_states + i) = (uint64_t) state_nid;

    i = i + 1;
  }

  i = 0;

  while (i < number_of_zeros) {
    *(zero_states + i) = (uint64_t) state_of_declaration((char*) *(zero_symbols + i));

    i = i + 1;
  }

  i = 0;

  while (i < number_of_state_lines) {
    state_nid = (uint64_t*) *(state_lines + i);

    if (has_next(state_nid) == 0) {
      printf("%s: state %s in %s has no next and is open in every step, a count is over the initial state only\n", selfie_name,
        (char*) get_arg1(state_nid), model_name);

      exit(EXITCODE_BADARGUMENTS);
    }

    if (*(uninitialized_states + get_nid(state_nid))) {
      declared = 0;

      j = 0;

      while (j < number_of_zeros) {
        if (*(zero_states + j) == (uint64_t) state_nid)
          declared = 1;

        j = j + 1;
      }

      if (declared == 0) {
        // not zeroed: all bits of all elements must be counted over
        covered = 0;

        j = 0;

        while (j < number_of_overs) {
          if (*(over_states + j) == (uint64_t) state_nid)
            covered = covered + *(over_bits + j);

          j = j + 1;
        }

        if (covered < elements_of_state(state_nid) * bits_of_state(state_nid)) {
          printf("%s: state %s in %s is open: %lu of its %lu bits are neither counted over nor fixed\n", selfie_name,
            (char*) get_arg1(state_nid),
            model_name,
            elements_of_state(state_nid) * bits_of_state(state_nid) - covered,
            elements_of_state(state_nid) * bits_of_state(state_nid));

          exit(EXITCODE_BADARGUMENTS);
        }
      }
    }

    i = i + 1;
  }
}

uint64_t read_element(uint64_t* state_nid, uint64_t index) {
  if (is_bitvector(get_sid(state_nid)))
    return get_state(state_nid);
  else
    return read_array_raw(state_nid, index);
}

void write_element(uint64_t* state_nid, uint64_t index, uint64_t value) {
  if (is_bitvector(get_sid(state_nid)))
    set_state(state_nid, value);
  else
    write_array_raw(state_nid, index, value);
}

void take_snapshot() {
  uint64_t i;
  uint64_t* state_nid;
  uint64_t* sid;

  // the state before the first step, as initialized and loaded, with all
  // open bits zero; the code segment never changes and is not copied

  snapshot = smalloc(number_of_state_lines * sizeof(uint64_t));

  i = 0;

  while (i < number_of_state_lines) {
    state_nid = (uint64_t*) *(state_lines + i);

    sid = get_sid(state_nid);

    if (is_bitvector(sid))
      *(snapshot + i) = get_state(state_nid);
    else if (sid != SID_CODE_STATE) {
      // a state that only initializes another one has no array of its own
      if (get_state(state_nid) != 0)
        *(snapshot + i) = (uint64_t) copy_array(sid, (uint64_t*) get_state(state_nid), allocate_array(sid));
      else
        *(snapshot + i) = 0;
    }

    i = i + 1;
  }
}

void set_world(uint64_t world) {
  uint64_t i;
  uint64_t* state_nid;
  uint64_t* sid;
  uint64_t worlds;

  // all states are as before the first step, but for the elements fixed
  // and the bits counted over, which are the digits of the world; the
  // bits of an element above the ones counted over stay as fixed

  i = 0;

  while (i < number_of_state_lines) {
    state_nid = (uint64_t*) *(state_lines + i);

    sid = get_sid(state_nid);

    if (is_bitvector(sid))
      set_state(state_nid, *(snapshot + i));
    else if (sid != SID_CODE_STATE)
      if (*(snapshot + i) != 0)
        copy_array(sid, (uint64_t*) *(snapshot + i), (uint64_t*) get_state(state_nid));

    set_step(state_nid, current_step);

    i = i + 1;
  }

  i = 0;

  while (i < number_of_fixed) {
    write_element((uint64_t*) *(fixed_states + i), *(fixed_indices + i), *(fixed_values + i));

    i = i + 1;
  }

  i = 0;

  while (i < number_of_overs) {
    state_nid = (uint64_t*) *(over_states + i);

    worlds = two_to_the_power_of(*(over_bits + i));

    write_element(state_nid, *(over_indices + i),
      read_element(state_nid, *(over_indices + i)) / worlds * worlds + world % worlds);

    world = world / worlds;

    i = i + 1;
  }
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// --------------------------- REFERENCE ---------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t property_index(uint64_t* line) {
  uint64_t i;

  i = 0;

  while (i < number_of_property_lines) {
    if (*(property_lines + i) == (uint64_t) line)
      return i;

    i = i + 1;
  }

  return i;
}

uint64_t run_world() {
  uint64_t i;
  uint64_t halt;

  // runs the model from the state it is in until a bad state is reached,
  // a constraint is violated, no state changes any more, or the bound on
  // steps is reached; a step that a property stops is counted, as bitr
  // counts it; all lines are left in the step the next world begins in

  world_steps = 0;

  while (1) {
    next_step = next_step + 1;

    world_property = violated_property();

    if (world_property != UNUSED) {
      skip_nexts();

      current_step = next_step;

      world_steps = world_steps + 1;

      if (get_op(world_property) == OP_BAD)
        return WORLD_BAD;
      else
        return WORLD_EXCLUDED;
    }

    if (max_steps > 0)
      if (world_steps >= max_steps) {
        skip_nexts();

        current_step = next_step;

        return WORLD_OPEN;
      }

    halt = 1;

    i = 0;

    while (i < number_of_next_lines) {
      halt = halt * eval_next((uint64_t*) *(next_lines + i));

      i = i + 1;
    }

    apply_nexts();

    current_step = next_step;

    world_steps = world_steps + 1;

    if (halt)
      return WORLD_HALTED;
  }
}

void print_world(uint64_t world, uint64_t outcome) {
  if (outcome == WORLD_BAD)
    printf("%s: world %lu: bad %s after %lu instructions\n", selfie_name, world, (char*) get_arg2(world_property), world_steps);
  else if (outcome == WORLD_EXCLUDED)
    printf("%s: world %lu: constraint %s violated after %lu instructions\n", selfie_name, world, (char*) get_arg2(world_property), world_steps);
  else if (outcome == WORLD_OPEN)
    printf("%s: world %lu: open after %lu instructions\n", selfie_name, world, world_steps);
}

void reference() {
  uint64_t worlds;
  uint64_t world;
  uint64_t outcome;
  uint64_t i;
  uint64_t* found;
  uint64_t* open;
  uint64_t* total;
  uint64_t* one;
  uint64_t halted;
  uint64_t excluded;
  uint64_t last_halt;

  // the count by enumeration: every world is run, and is bad, halted,
  // open at the bound, or excluded by a constraint; the count of the
  // question is between found and found plus open

  bad_counts = zmalloc(number_of_property_lines * sizeof(uint64_t));
  bad_firsts = zmalloc(number_of_property_lines * sizeof(uint64_t));
  bad_lasts  = zmalloc(number_of_property_lines * sizeof(uint64_t));

  found = new_count(0);
  open  = new_count(0);
  total = new_count(0);
  one   = new_count(1);

  halted    = 0;
  excluded  = 0;
  last_halt = 0;

  worlds = two_to_the_power_of(bits_over);

  world = 0;

  while (world < worlds) {
    set_world(world);

    outcome = run_world();

    if (printing_worlds)
      print_world(world, outcome);

    if (outcome == WORLD_EXCLUDED)
      excluded = excluded + 1;
    else {
      count_add(total, one);

      if (outcome == WORLD_BAD) {
        count_add(found, one);

        i = property_index(world_property);

        if (*(bad_counts + i) == 0)
          *(bad_firsts + i) = world_steps;
        else if (world_steps < *(bad_firsts + i))
          *(bad_firsts + i) = world_steps;

        if (world_steps > *(bad_lasts + i))
          *(bad_lasts + i) = world_steps;

        *(bad_counts + i) = *(bad_counts + i) + 1;
      } else if (outcome == WORLD_OPEN)
        count_add(open, one);
      else {
        halted = halted + 1;

        if (world_steps > last_halt)
          last_halt = world_steps;
      }
    }

    world = world + 1;
  }

  i = 0;

  while (i < number_of_property_lines) {
    if (*(bad_counts + i) > 0)
      printf("%s: %lu worlds reach bad %s after %lu to %lu instructions\n", selfie_name,
        *(bad_counts + i),
        (char*) get_arg2((uint64_t*) *(property_lines + i)),
        *(bad_firsts + i),
        *(bad_lasts + i));

    i = i + 1;
  }

  if (halted > 0)
    printf("%s: %lu worlds halt after at most %lu instructions\n", selfie_name, halted, last_halt);

  if (excluded > 0)
    printf("%s: %lu assignments violate a constraint and are no worlds\n", selfie_name, excluded);

  if (count_mantissa(open) > 0) {
    printf("%s: ", selfie_name);
    print_count(open);
    printf(" worlds are open after %lu instructions\n", max_steps);
  }

  printf("%s: count ", selfie_name);
  print_count(found);

  if (count_mantissa(open) > 0) {
    count_add(open, found);

    printf(" to ");
    print_count(open);
  }

  printf(" of ");
  print_count(total);
  printf(" worlds, entropy ");
  print_entropy(found);

  if (count_mantissa(open) > 0) {
    printf(" to ");
    print_entropy(open);
  }

  printf(" of ");
  print_entropy(total);
  printf(" bits\n");
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ---------------------------- FORMULA ----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t formula_character() {
  if (formula_pos < formula_size)
    return load_character(formula_text, formula_pos);
  else
    // the end of the file
    return 0;
}

void skip_formula_blanks() {
  uint64_t c;

  // blanks, tabs, and ends of lines: 32, 9, 13, and 10

  c = formula_character();

  while (1) {
    if (c == 10)
      formula_line = formula_line + 1;
    else if (c != 32)
      if (c != 9)
        if (c != 13)
          return;

    formula_pos = formula_pos + 1;

    c = formula_character();
  }
}

void skip_formula_line() {
  uint64_t c;

  c = formula_character();

  while (c != 10) {
    if (c == 0)
      return;

    formula_pos = formula_pos + 1;

    c = formula_character();
  }
}

uint64_t scan_formula_number() {
  uint64_t c;
  uint64_t n;

  c = formula_character();

  if (c < '0')
    formula_error("number expected");
  else if (c > '9')
    formula_error("number expected");

  n = 0;

  while (c >= '0') {
    if (c > '9')
      return n;

    n = n * 10 + c - '0';

    formula_pos = formula_pos + 1;

    c = formula_character();
  }

  return n;
}

void formula_error(char* message) {
  printf("%s: %s in line %lu of %s\n", selfie_name, message, formula_line, formula_name);

  exit(EXITCODE_SCANNERERROR);
}

void load_formula(char* name) {
  uint64_t c;
  uint64_t clause;
  uint64_t literals;
  uint64_t clauses;
  uint64_t size;
  uint64_t* buffer;
  uint64_t negative;
  uint64_t variable;

  // a formula in DIMACS format: comment lines that begin with c, a line
  // p cnf with the numbers of variables and clauses, and the clauses, each
  // a list of variables from 1 on, negated by a minus, that ends with 0

  formula_name = name;

  formula_text = (char*) read_whole_file(name);
  formula_size = model_size;
  formula_pos  = 0;
  formula_line = 1;

  skip_formula_blanks();

  while (formula_character() == 'c') {
    skip_formula_line();
    skip_formula_blanks();
  }

  if (formula_character() != 'p')
    formula_error("p cnf expected");

  formula_pos = formula_pos + 1;

  skip_formula_blanks();

  if (formula_character() != 'c')
    formula_error("p cnf expected");

  // c, n, f
  formula_pos = formula_pos + 3;

  skip_formula_blanks();

  variable = scan_formula_number();

  skip_formula_blanks();

  clauses = scan_formula_number();

  reset_formula(variable);

  // a clause has no more literals than there are characters left
  buffer = smalloc((formula_size - formula_pos + 1) * sizeof(uint64_t));

  clause   = 0;
  size     = 0;
  literals = 0;

  while (clause < clauses) {
    skip_formula_blanks();

    c = formula_character();

    while (c == 'c') {
      skip_formula_line();
      skip_formula_blanks();

      c = formula_character();
    }

    negative = 0;

    if (c == '-') {
      negative = 1;

      formula_pos = formula_pos + 1;
    }

    variable = scan_formula_number();

    if (variable == 0) {
      // the end of a clause
      add_clause(buffer, size);

      clause = clause + 1;

      size = 0;
    } else if (variable > number_of_variables)
      formula_error("variable is not declared");
    else {
      *(buffer + size) = 2 * (variable - 1) + negative;

      size = size + 1;

      literals = literals + 1;
    }
  }

  end_formula();

  printf("%s: %lu clauses over %lu variables with %lu literals loaded from %s\n", selfie_name,
    number_of_clauses, number_of_variables, literals, formula_name);
}

void reset_formula(uint64_t variables) {
  uint64_t i;

  // a formula over so many variables and no clauses yet, in the memory of
  // the formula before, if that is enough

  number_of_variables = variables;

  if (variables > variable_capacity) {
    // twice as much as before, since what was made before is not given back

    variable_capacity = 2 * variable_capacity;

    if (variables > variable_capacity)
      variable_capacity = variables;

    watch_lists      = zmalloc(2 * variable_capacity * sizeof(uint64_t));
    watch_sizes      = zmalloc(2 * variable_capacity * sizeof(uint64_t));
    watch_capacities = zmalloc(2 * variable_capacity * sizeof(uint64_t));

    literal_values   = zmalloc(2 * variable_capacity * sizeof(uint64_t));
    variable_levels  = zmalloc(variable_capacity * sizeof(uint64_t));
    variable_reasons = zmalloc(variable_capacity * sizeof(uint64_t));
    variable_seen    = zmalloc(variable_capacity * sizeof(uint64_t));
    variable_phases  = zmalloc(variable_capacity * sizeof(uint64_t));

    variable_activities = zmalloc(variable_capacity * sizeof(uint64_t));

    heap_variables = smalloc(variable_capacity * sizeof(uint64_t));
    heap_positions = zmalloc(variable_capacity * sizeof(uint64_t));

    level_stamps = zmalloc((variable_capacity + 1) * sizeof(uint64_t));

    seen_stack = smalloc(variable_capacity * sizeof(uint64_t));

    learned_from = smalloc((variable_capacity + 1) * sizeof(uint64_t));
    learned    = smalloc((variable_capacity + 1) * sizeof(uint64_t));

    level_zeros = smalloc((variable_capacity + 1) * sizeof(uint64_t));

    model_values   = zmalloc(variable_capacity * sizeof(uint64_t));
    literal_occurs = zmalloc(2 * variable_capacity * sizeof(uint64_t));

    trail = smalloc(variable_capacity * sizeof(uint64_t));

    ledger_empty     = zmalloc((variable_capacity + 1) * sizeof(uint64_t));
    ledger_full      = zmalloc((variable_capacity + 1) * sizeof(uint64_t));
    ledger_propagate = zmalloc((variable_capacity + 1) * sizeof(uint64_t));
    ledger_pure      = zmalloc((variable_capacity + 1) * sizeof(uint64_t));
    ledger_learn     = zmalloc((variable_capacity + 1) * sizeof(uint64_t));
    ledger_open      = zmalloc((variable_capacity + 1) * sizeof(uint64_t));
  } else {
    i = 0;

    while (i < variables) {
      *(literal_values + 2 * i)     = VALUE_OPEN;
      *(literal_values + 2 * i + 1) = VALUE_OPEN;
      *(variable_levels + i)  = 0;
      *(variable_reasons + i) = 0;
      *(variable_seen + i)    = 0;
      *(variable_phases + i)  = VALUE_OPEN;

      *(variable_activities + i) = 0;

      *(heap_positions + i) = 0;

      *(level_stamps + i) = 0;

      *(watch_sizes + 2 * i)     = 0;
      *(watch_sizes + 2 * i + 1) = 0;

      i = i + 1;
    }

    *(level_stamps + variables) = 0;
  }

  trail_size  = 0;
  trail_level = 0;
  propagated  = 0;

  // the heap is made when it is first asked for, of the variables open then

  heap_size = 0;
  heap_made = 0;

  first_open = 0;

  if (clause_capacity == 0) {
    clause_capacity  = 1024;
    literal_capacity = 4096;

    clause_starts   = smalloc((clause_capacity + 1) * sizeof(uint64_t));
    clause_literals = smalloc(literal_capacity * sizeof(uint64_t));
    clause_glues    = zmalloc((clause_capacity + 1) * sizeof(uint64_t));
    clause_deleted  = zmalloc((clause_capacity + 1) * sizeof(uint64_t));
    clause_attached = zmalloc((clause_capacity + 1) * sizeof(uint64_t));
  }

  number_of_clauses     = 0;
  number_of_all_clauses = 0;

  *clause_starts = 0;
}

void end_formula() {
  // the clauses so far are the formula; clauses added from here on follow from it

  number_of_clauses = number_of_all_clauses;
}

void add_clause(uint64_t* literals, uint64_t size) {
  uint64_t first;
  uint64_t i;

  // a clause that follows from the formula, behind the clauses there are

  first = *(clause_starts + number_of_all_clauses);

  if (number_of_all_clauses + 1 > clause_capacity) {
    clause_capacity = run_size(RUN_CLAUSE, clause_capacity);

    clause_starts   = extend_words(clause_starts, number_of_all_clauses + 1, clause_capacity + 1);
    clause_glues    = extend_words(clause_glues, number_of_all_clauses, clause_capacity + 1);
    clause_deleted  = extend_words(clause_deleted, number_of_all_clauses, clause_capacity + 1);
    clause_attached = extend_words(clause_attached, number_of_all_clauses, clause_capacity + 1);
  }

  if (first + size > literal_capacity) {
    literal_capacity = run_size(RUN_LITERAL, first + size);

    clause_literals = extend_words(clause_literals, first, literal_capacity);
  }

  i = 0;

  while (i < size) {
    *(clause_literals + first + i) = *(literals + i);

    i = i + 1;
  }

  // the memory may be of a clause of a formula before
  *(clause_glues + number_of_all_clauses)    = 0;
  *(clause_deleted + number_of_all_clauses)  = 0;
  *(clause_attached + number_of_all_clauses) = 0;

  number_of_all_clauses = number_of_all_clauses + 1;

  *(clause_starts + number_of_all_clauses) = first + size;
}

uint64_t negation(uint64_t literal) {
  if (literal_is_negative(literal))
    return literal - 1;
  else
    return literal + 1;
}

uint64_t literal_variable(uint64_t literal)    { return literal / 2; }
uint64_t literal_is_negative(uint64_t literal) { return literal % 2; }

uint64_t literal_value(uint64_t literal) {
  // open, true, or false

  return *(literal_values + literal);
}

void print_literal(uint64_t fd, uint64_t literal) {
  // as in DIMACS: variables from 1 on, negated by a minus

  if (literal_is_negative(literal))
    dprintf(fd, "-%lu", literal_variable(literal) + 1);
  else
    dprintf(fd, "%lu", literal_variable(literal) + 1);
}

void assign_literal(uint64_t literal) {
  // the region becomes its half in which the literal is true

  *(literal_values + literal)           = VALUE_TRUE;
  *(literal_values + negation(literal)) = VALUE_FALSE;

  *(variable_levels + literal_variable(literal))  = trail_level;
  *(variable_reasons + literal_variable(literal)) = 0;

  *(trail + trail_size) = literal;

  trail_size = trail_size + 1;
}

void suppose_literal(uint64_t literal) {
  // a half that no clause singles out: by a split, or by a pure literal

  trail_level = trail_level + 1;

  assign_literal(literal);
}

void imply_literal(uint64_t literal, uint64_t clause) {
  // the half that a clause leaves: its other half is empty by the clause

  assign_literal(literal);

  *(variable_reasons + literal_variable(literal)) = clause + 1;
}

void unassign_to(uint64_t mark) {
  // the region becomes what it was when the trail had mark literals

  while (trail_size > mark) {
    trail_size = trail_size - 1;

    // the value is remembered as the phase of the variable
    *(variable_phases + literal_variable(*(trail + trail_size))) = *(literal_values + 2 * literal_variable(*(trail + trail_size)));

    *(literal_values + *(trail + trail_size))           = VALUE_OPEN;
    *(literal_values + negation(*(trail + trail_size))) = VALUE_OPEN;

    if (heap_made)
      if (*(heap_positions + literal_variable(*(trail + trail_size))) == 0)
        heap_insert(literal_variable(*(trail + trail_size)));

    if (variable_order(literal_variable(*(trail + trail_size))) < first_open)
      first_open = variable_order(literal_variable(*(trail + trail_size)));
  }

  if (trail_size == 0)
    trail_level = 0;
  else
    trail_level = *(variable_levels + literal_variable(*(trail + trail_size - 1)));

  if (propagated > trail_size)
    propagated = trail_size;
}

void formula_reference() {
  uint64_t worlds;
  uint64_t world;
  uint64_t bits;
  uint64_t variable;
  uint64_t clause;
  uint64_t i;
  uint64_t satisfied;
  uint64_t* found;
  uint64_t* total;
  uint64_t* one;

  // the count by enumeration: every assignment is a world, and is counted
  // if every clause has a true literal

  if (number_of_variables > MAX_REFERENCE_VARIABLES) {
    printf("%s: %lu variables are more than the %lu the reference counts over\n", selfie_name, number_of_variables, MAX_REFERENCE_VARIABLES);

    exit(EXITCODE_BADARGUMENTS);
  }

  found = new_count(0);
  one   = new_count(1);

  worlds = two_to_the_power_of(number_of_variables);

  world = 0;

  while (world < worlds) {
    bits = world;

    variable = 0;

    while (variable < number_of_variables) {
      if (bits % 2) {
        *(literal_values + 2 * variable)     = VALUE_TRUE;
        *(literal_values + 2 * variable + 1) = VALUE_FALSE;
      } else {
        *(literal_values + 2 * variable)     = VALUE_FALSE;
        *(literal_values + 2 * variable + 1) = VALUE_TRUE;
      }

      bits = bits / 2;

      variable = variable + 1;
    }

    satisfied = 1;

    clause = 0;

    while (clause < number_of_clauses) {
      satisfied = 0;

      i = *(clause_starts + clause);

      while (i < *(clause_starts + clause + 1)) {
        if (literal_value(*(clause_literals + i)) == VALUE_TRUE) {
          satisfied = 1;

          i = *(clause_starts + clause + 1);
        } else
          i = i + 1;
      }

      if (satisfied)
        clause = clause + 1;
      else
        clause = number_of_clauses;
    }

    if (satisfied)
      count_add(found, one);

    world = world + 1;
  }

  total = count_of_power(number_of_variables);

  printf("%s: count ", selfie_name);
  print_count(found);
  printf(" of ");
  print_count(total);
  printf(" worlds, entropy ");
  print_entropy(found);
  printf(" of ");
  print_entropy(total);
  printf(" bits\n");
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ----------------------------- LOOP ------------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t* count_of_power(uint64_t exponent) {
  uint64_t* count;

  // 2^exponent: the number of worlds of a region with that many open bits

  count = new_count(1);

  *(count + 1) = exponent;

  return count;
}

void enter(uint64_t* ledger, uint64_t exponent) {
  // one more region of 2^exponent worlds; with carry a question is only
  // asked whether, and has no ledgers

  if (carry_started == 0)
    *(ledger + exponent) = *(ledger + exponent) + 1;
}

uint64_t* count_of_ledger(uint64_t* ledger) {
  return count_of_regions(ledger, number_of_variables);
}

uint64_t* count_of_regions(uint64_t* ledger, uint64_t largest) {
  uint64_t* count;
  uint64_t* regions;
  uint64_t exponent;

  // the worlds of a ledger as a count, from the largest regions down, so
  // that a count that does not fit loses its smallest regions

  count = new_count(0);

  exponent = largest + 1;

  while (exponent > 0) {
    exponent = exponent - 1;

    if (*(ledger + exponent) > 0) {
      regions = new_count(*(ledger + exponent));

      *(regions + 1) = *(regions + 1) + exponent;

      count_add(count, regions);
    }
  }

  return count;
}

uint64_t ledgers_account() {
  uint64_t exponent;
  uint64_t regions;

  // the regions of all ledgers are all 2^n worlds, each once: two regions
  // of a size are one region of the next size, from the smallest up, and
  // what is left is one region of all worlds

  regions = 0;

  exponent = 0;

  while (exponent < number_of_variables) {
    regions = regions
      + *(ledger_empty + exponent)
      + *(ledger_full + exponent)
      + *(ledger_propagate + exponent)
      + *(ledger_pure + exponent)
      + *(ledger_learn + exponent)
      + *(ledger_open + exponent);

    if (regions % 2 == 1)
      return 0;

    regions = regions / 2;

    exponent = exponent + 1;
  }

  regions = regions
    + *(ledger_empty + exponent)
    + *(ledger_full + exponent)
    + *(ledger_propagate + exponent)
    + *(ledger_pure + exponent)
    + *(ledger_learn + exponent)
    + *(ledger_open + exponent);

  return regions == 1;
}

uint64_t open_variables() {
  return number_of_variables - trail_size;
}

uint64_t ledger_size() {
  // the most variables a region of the question has open

  if (carry_started)
    return cone_size;
  else
    return number_of_variables;
}

void trace(char* event, uint64_t literal, uint64_t clause) {
  // the trace is the run of the loop in the order it happened: s for a
  // split on a literal, followed by the half in which it is true and the
  // half in which it is false; u for a literal that a clause makes true,
  // p for a pure literal, each followed by the half in which it is true;
  // e for a region that a clause makes empty; f for a full region; o for
  // a region not looked at; and, between regions, l for a clause learned,
  // see learn(), which is from then on a clause as the others, numbered
  // after them, r for a restart, after which the run begins again, and j for a
  // jump back to a region, which follows again

  if (trace_name == (char*) 0)
    return;

  dprintf(trace_fd, "%s", event);

  if (string_compare(event, "f") == 0)
    if (string_compare(event, "o") == 0) {
      if (string_compare(event, "e") == 0) {
        dprintf(trace_fd, " ");

        print_literal(trace_fd, literal);
      }

      if (string_compare(event, "s") == 0)
        if (string_compare(event, "p") == 0)
          dprintf(trace_fd, " %lu", clause + 1);
    }

  dprintf(trace_fd, "\n");
}

uint64_t is_answered() {
  // whether is answered by the first world found

  if (asking_whether)
    return found_regions > 0;
  else
    return 0;
}

void enter_region() {
  uint64_t c;

  // the region the trail describes is open: a new row of the table of open regions

  if (region_depth == region_capacity) {
    c = 2 * region_capacity + 64;

    region_marks    = grow_words(region_marks, region_capacity, c);
    region_splits   = grow_words(region_splits, region_capacity, c);
    region_clauses  = grow_words(region_clauses, region_capacity, c);
    region_literals = grow_words(region_literals, region_capacity, c);
    region_halves   = grow_words(region_halves, region_capacity, c);

    region_capacity = c;
  }

  *(region_marks + region_depth) = trail_size;

  region_depth = region_depth + 1;
}

void leave_region() {
  // the region is disposed of: the trail is as it was before it

  region_depth = region_depth - 1;

  unassign_to(*(region_marks + region_depth));
}

uint64_t give_up_question() {
  // a question that may be given up and has done as much work as it may
  // gives up its open regions, as if the loop were to begin again

  if (question_limit == 0)
    return 0;

  if (clauses_visited + heap_steps <= question_limit)
    return 0;

  question_gave_up = 1;

  restarting = 1;

  jumping = 0;

  return 1;
}

void keep_reached() {
  uint64_t i;
  uint64_t variable;

  // the values of the variables reached, all of them decided

  i = 0;

  while (i < reach_size) {
    variable = *(reach_variables + i);

    *(model_values + variable) = *(literal_values + 2 * variable);

    i = i + 1;
  }
}

uint64_t bracket_region() {
  uint64_t outcome;
  uint64_t literal;
  uint64_t variable;

  // brackets the region and, if the bracket is undecided, splits it: returns
  // REGION_SPLIT with the first half on the trail, or REGION_DONE

  outcome = bracket();

  // the trail of the region as the bracket left it, and the clauses it knows
  *(region_splits + region_depth - 1)  = trail_size;
  *(region_clauses + region_depth - 1) = number_of_all_clauses;

  if (outcome == BRACKET_EMPTY) {
    if (bracket_clause < number_of_clauses)
      enter(ledger_empty, open_variables());
    else
      // empty by a clause that was learned
      enter(ledger_learn, open_variables());

    trace("e", 0, bracket_clause);

    empty_regions = empty_regions + 1;

    if (bracket_learns)
      learn(bracket_clause);

    if (trail_level > 0)
      // else the region of all worlds is empty, which is the answer
      if (give_up_question())
        return REGION_DONE;

    if (estimate_branches)
      if (asking_whether)
        if (branch_gave_up == 0)
          if (clauses_visited > branch_budget) {
            // a question that is not answered by now is one of those on which
            // the order does better: it begins again, in order, with nothing learned
            branch_gave_up = 1;
            forgetting_all = 1;

            restarting = 1;

            jumping = 0;
          }

    if (estimate_restarts)
      if (asking_whether)
        if (trail_level > 0) {
          empty_since_restart = empty_since_restart + 1;

          if (empty_since_restart >= restart_limit) {
            // the open regions are given up, what was learned is kept
            restarting = 1;

            jumping = 0;
          }
        }

    if (jumping)
      if (region_depth == 1) {
        // the region of all worlds is empty by what its bracket supposed:
        // there is no region to jump back to, the loop begins again
        jumping = 0;

        restarting = 1;
      }

    return REGION_DONE;
  } else if (outcome == BRACKET_FULL) {
    enter(ledger_full, open_variables());

    found_regions = found_regions + 1;

    trace("f", 0, 0);

    if (model_found == 0) {
      // the first world found, with the open variables true
      model_found = 1;

      if (reaching) {
        // the world is asked only for what the question reaches
        keep_reached();

        variable = number_of_variables;
      } else
        variable = 0;

      while (variable < number_of_variables) {
        if (*(literal_values + 2 * variable) == VALUE_FALSE)
          *(model_values + variable) = VALUE_FALSE;
        else
          *(model_values + variable) = VALUE_TRUE;

        variable = variable + 1;
      }
    }

    return REGION_DONE;
  }

  undecided_regions = undecided_regions + 1;

  if (give_up_question())
    return REGION_DONE;

  literal = estimate();

  trace("s", literal, 0);

  suppose_literal(literal);

  bracket_from = number_of_all_clauses;

  *(region_literals + region_depth - 1) = literal;
  *(region_halves + region_depth - 1)   = 1;

  return REGION_SPLIT;
}

uint64_t resume_region() {
  uint64_t region;

  // a half of the region was disposed of: returns REGION_SPLIT with the other
  // half on the trail, REGION_AGAIN if the loop jumped back to this region,
  // which is then bracketed and split again, with what was learned since, or
  // REGION_DONE

  region = region_depth - 1;

  unassign_to(*(region_splits + region));

  if (restarting)
    return REGION_DONE;

  if (jumping) {
    if (trail_level <= jump_level) {
      // the jump ends here; what was learned since this region was bracketed
      // is new to it
      jumping = 0;

      jumps = jumps + 1;

      bracket_from = *(region_clauses + region);

      if (trace_name != (char*) 0)
        // j for a jump back to the region so many splits deep, which
        // follows again: what the trace said of it since is void
        dprintf(trace_fd, "j %lu\n", region_depth);

      return REGION_AGAIN;
    } else if (region_depth == 1) {
      // no region to jump back to: the level is one of this bracket's
      // own suppositions, so the loop begins again instead
      jumping = 0;

      restarting = 1;
    }

    return REGION_DONE;
  }

  if (*(region_halves + region) == 2)
    return REGION_DONE;

  if (is_answered()) {
    // the other half is not looked at
    enter(ledger_open, open_variables() - 1);

    trace("o", 0, 0);

    return REGION_DONE;
  }

  // the other half: the literal is false, and what was learned in the first
  // half may say more about it

  suppose_literal(negation(*(region_literals + region)));

  bracket_from = *(region_clauses + region);

  *(region_halves + region) = 2;

  return REGION_SPLIT;
}

void count_region() {
  uint64_t next;

  // count of bitr.md, for the region the trail describes: brackets it and, if
  // the bracket is undecided, splits it and does the same with the halves;
  // leaves the trail as it found it. The regions that are split and not yet
  // disposed of are a table and not calls of this procedure, since there are
  // as many as variables were split on, and a stack is small

  enter_region();

  next = REGION_AGAIN;

  while (region_depth > 0) {
    if (next == REGION_DONE)
      // a half of the region at hand was disposed of
      next = resume_region();
    else
      next = bracket_region();

    if (next == REGION_SPLIT)
      enter_region();
    else if (next == REGION_DONE)
      leave_region();
  }
}

void clear_ledger(uint64_t* ledger) {
  uint64_t exponent;

  if (carry_started)
    return;

  exponent = 0;

  while (exponent <= ledger_size()) {
    *(ledger + exponent) = 0;

    exponent = exponent + 1;
  }
}

void print_model() {
  uint64_t variable;

  printf("%s: %s is satisfiable with ", selfie_name, formula_name);

  variable = 0;

  while (variable < number_of_variables) {
    if (*(model_values + variable) == VALUE_FALSE)
      printf("-%lu ", variable + 1);
    else
      printf("%lu ", variable + 1);

    variable = variable + 1;
  }

  printf("\n");
}

void print_interval(uint64_t* total) {
  uint64_t* found;
  uint64_t* open;
  uint64_t* top;

  // the count is between the worlds found and the worlds found plus the
  // worlds not looked at

  found = count_of_ledger(ledger_full);
  open  = count_of_ledger(ledger_open);

  printf("%s: count ", selfie_name);
  print_count(found);

  if (count_mantissa(open) > 0) {
    top = count_of_ledger(ledger_full);

    count_add(top, open);

    printf(" to ");
    print_count(top);
  } else
    top = found;

  printf(" of ");
  print_count(total);
  printf(" worlds, entropy ");
  print_entropy(found);

  if (top != found) {
    printf(" to ");
    print_entropy(top);
  }

  printf(" of ");
  print_entropy(total);
  printf(" bits\n");
}

void print_ledger() {
  // every world is disposed of by exactly one rule: a conservation law

  printf("%s: ledger: ", selfie_name);
  print_count(count_of_ledger(ledger_empty));
  printf(" empty, ");
  print_count(count_of_ledger(ledger_full));
  printf(" full, ");
  print_count(count_of_ledger(ledger_propagate));
  printf(" by propagation, ");
  print_count(count_of_ledger(ledger_pure));
  printf(" by pure literals, ");
  print_count(count_of_ledger(ledger_learn));
  printf(" by learned clauses, ");
  print_count(count_of_ledger(ledger_open));
  printf(" open: ");

  if (jumps > 0) {
    // regions were given up without being taken out of the ledger
    printf("a report, after %lu jumps\n", jumps);

    return;
  }

  if (ledgers_account())
    printf("all ");
  else
    printf("ledger error: not all ");

  print_count(count_of_power(number_of_variables));
  printf(" worlds\n");

  if (ledgers_account() == 0)
    exit(EXITCODE_SYSTEMERROR);
}

void measure_question() {
  uint64_t words;

  // the regions and the work of the question that the loop just answered,
  // and the words of its formula with what was learned

  measure_regions = measure_regions + brackets_taken;
  measure_work    = measure_work + number_of_clauses + clauses_visited + heap_steps;

  heap_steps = 0;

  words = *(clause_starts + number_of_clauses) + number_of_clauses + peak_words;

  if (words > measure_clauses)
    measure_clauses = words;
}

void print_measures() {
  uint64_t kept;

  // in words: two per gate, a bit vector by its bits and one, six per array
  // node, and a state of a path as one

  kept = measure_clauses;

  if (checking_bmc)
    kept = kept + 2 * aig_ands + bv_words + 6 * arr_count + max_paths * number_of_slots;

  if (good_states != (uint64_t*) 0)
    // the state of the runs from any state
    kept = kept + number_of_slots;

  kept = kept + lemma_words;

  printf("%s: measure: %lu regions, %lu work, %lu kept\n", selfie_name, measure_regions, measure_work + characters_read, kept);
}

void print_measure() {
  printf("%s: %lu regions undecided, %lu brackets, %lu clauses visited, ", selfie_name,
    undecided_regions, brackets_taken, clauses_visited);
  printf("%lu clauses learned with %lu literals, %lu forgotten, %lu restarts, %lu jumps\n",
    learned_clauses, learned_literals, forgotten_clauses, restarts, jumps);
}

void reset_loop() {
  // a run begins with nothing found, nothing learned, and nothing measured

  peak_remembered = 0;

  remembered_words = 0;
  peak_words       = 0;

  clear_ledger(ledger_empty);
  clear_ledger(ledger_full);
  clear_ledger(ledger_propagate);
  clear_ledger(ledger_pure);
  clear_ledger(ledger_learn);
  clear_ledger(ledger_open);

  found_regions = 0;
  model_found   = 0;

  undecided_regions = 0;
  empty_regions     = 0;
  brackets_taken    = 0;
  clauses_visited   = 0;

  restarting   = 0;
  restarts     = 0;

  branch_gave_up = 0;
  forgetting_all = 0;

  jumping      = 0;
  jumps        = 0;
  region_depth = 0;

  learned_clauses    = 0;
  learned_literals   = 0;
  remembered_clauses = 0;
  forgotten_clauses  = 0;

  activity_increment  = 1;
  empty_since_restart = 0;

  restart_limit = first_restart_limit;

  if (carry_started)
    // the formula of the run: its clauses are all there are, and only the
    // first question's are counted as the formula
    branch_budget = BRANCH_WORK_PER_CLAUSE * number_of_all_clauses;
  else
    branch_budget = BRANCH_WORK_PER_CLAUSE * number_of_clauses;

  if (first_reduce_limit == 0)
    reduce_limit = number_of_clauses / 2 + 100;
  else
    reduce_limit = first_reduce_limit;

  bracket_from = 0;
}

uint64_t solve() {
  uint64_t increment;
  uint64_t remembered;
  uint64_t limit;
  uint64_t learned_before;
  uint64_t words;

  // the loop on the formula: returns 1 if a world was found, with the first
  // one in model_values, and 0 if there is none

  increment      = activity_increment;
  remembered     = remembered_clauses;
  limit          = reduce_limit;
  learned_before = learned_clauses;
  words          = remembered_words;

  reset_loop();

  if (carry_started) {
    // the formula of the run: the question examines the clauses it added,
    // and the activities and when to forget go on from the question before

    bracket_from = carry_new;

    activity_increment = increment;

    if (carry_question > 0) {
      remembered_clauses = remembered;
      remembered_words   = words;
      reduce_limit       = limit;
      learned_clauses    = learned_before;
    }
  }

  question_gave_up = 0;

  count_region();

  if (question_gave_up)
    restarting = 0;

  while (restarting) {
    // the loop begins again in the region of all worlds, and so does the
    // ledger: the last run accounts for all worlds, by what the runs
    // before it learned

    restarting = 0;

    restarts = restarts + 1;

    if (forgetting_all) {
      if (remembered_clauses > 0)
        forget();

      forgetting_all = 0;
    }

    empty_since_restart = 0;

    restart_limit = restart_limit + restart_limit / 2;

    clear_ledger(ledger_empty);
    clear_ledger(ledger_full);
    clear_ledger(ledger_propagate);
    clear_ledger(ledger_pure);
    clear_ledger(ledger_learn);
    clear_ledger(ledger_open);

    if (trace_name != (char*) 0)
      // r for a restart: what follows is a run from the region of all worlds
      dprintf(trace_fd, "r\n");

    bracket_from = 0;

    if (carry_started)
      bracket_from = carry_new;

    count_region();

    if (question_gave_up)
      restarting = 0;
  }

  // 0 as well if the question was given up
  return found_regions > 0;
}

void loop() {
  // the loop on a formula from a file, with what it found and what it cost

  if (trace_name != (char*) 0) {
    trace_fd = open_write_only(trace_name, S_IRUSR_IWUSR_IRGRP_IROTH);

    if (signed_less_than(trace_fd, 0)) {
      printf("%s: could not create trace file %s\n", selfie_name, trace_name);

      exit(EXITCODE_IOERROR);
    }
  }

  solve();

  if (found_regions > 0) {
    if (asking_whether)
      print_model();
  } else
    // whether is only left open by a world found
    printf("%s: %s is unsatisfiable\n", selfie_name, formula_name);

  print_interval(count_of_power(number_of_variables));
  print_ledger();
  print_measure();

  measure_question();

  print_measures();
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ---------------------------- BRACKET ----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t scan_clauses() {
  uint64_t clause;
  uint64_t i;
  uint64_t literal;
  uint64_t value;
  uint64_t satisfied;
  uint64_t open;
  uint64_t all_satisfied;

  // looks at the clauses in order: the first clause without a true or an
  // open literal makes the region empty; if all clauses have a true
  // literal the region is full; if the bracket propagates, the first
  // clause with no true and one open literal is unit

  all_satisfied = 1;

  clause = 0;

  while (clause < number_of_all_clauses) {
    clauses_visited = clauses_visited + 1;

    satisfied = 0;
    open      = 0;

    i = *(clause_starts + clause);

    if (*(clause_deleted + clause))
      // a forgotten clause says nothing
      i = *(clause_starts + clause + 1);

    while (i < *(clause_starts + clause + 1)) {
      literal = *(clause_literals + i);

      value = literal_value(literal);

      if (value == VALUE_TRUE) {
        satisfied = 1;

        i = *(clause_starts + clause + 1);
      } else {
        if (value == VALUE_OPEN) {
          open = open + 1;

          bracket_literal = literal;
        }

        i = i + 1;
      }
    }

    if (*(clause_deleted + clause))
      satisfied = 1;

    if (satisfied == 0) {
      all_satisfied = 0;

      if (open == 0) {
        bracket_clause = clause;

        return BRACKET_EMPTY;
      } else if (open == 1)
        if (bracket_propagates) {
          bracket_clause = clause;

          return BRACKET_UNIT;
        }
    }

    clause = clause + 1;
  }

  if (all_satisfied)
    return BRACKET_FULL;
  else
    return BRACKET_UNDECIDED;
}

uint64_t find_pure_literal() {
  uint64_t clause;
  uint64_t i;
  uint64_t literal;
  uint64_t satisfied;

  // a literal is pure if it is open and its negation occurs in no clause
  // that is not yet satisfied: making it true loses worlds, but not all,
  // unless there are none; returns 1 and the first pure literal, or 0

  literal = 0;

  while (literal < 2 * number_of_variables) {
    *(literal_occurs + literal) = 0;

    literal = literal + 1;
  }

  clause = 0;

  while (clause < number_of_all_clauses) {
    clauses_visited = clauses_visited + 1;

    satisfied = *(clause_deleted + clause);

    i = *(clause_starts + clause);

    while (i < *(clause_starts + clause + 1)) {
      if (literal_value(*(clause_literals + i)) == VALUE_TRUE) {
        satisfied = 1;

        i = *(clause_starts + clause + 1);
      } else
        i = i + 1;
    }

    if (satisfied == 0) {
      i = *(clause_starts + clause);

      while (i < *(clause_starts + clause + 1)) {
        literal = *(clause_literals + i);

        if (literal_value(literal) == VALUE_OPEN)
          *(literal_occurs + literal) = 1;

        i = i + 1;
      }
    }

    clause = clause + 1;
  }

  literal = 0;

  while (literal < 2 * number_of_variables) {
    if (*(literal_occurs + literal)) {
      if (literal_is_negative(literal)) {
        if (*(literal_occurs + literal - 1) == 0) {
          bracket_literal = literal;

          return 1;
        }
      } else if (*(literal_occurs + literal + 1) == 0) {
        bracket_literal = literal;

        return 1;
      }
    }

    literal = literal + 1;
  }

  return 0;
}

void imply_by(uint64_t literal, uint64_t clause) {
  // the clause has no true literal and only this one open: the half of
  // the region in which the literal is false is empty

  if (clause < number_of_clauses)
    enter(ledger_propagate, open_variables() - 1);
  else
    // by a clause that was learned
    enter(ledger_learn, open_variables() - 1);

  trace("u", literal, clause);

  imply_literal(literal, clause);
}

void imply_reached(uint64_t literal, uint64_t clause) {
  // a variable that the question does not reach is not asked about: it stays
  // open, and the clause is satisfied by it

  if (reaching)
    if (*(reach_marks + literal_variable(literal)) != reach_mark)
      return;

  imply_by(literal, clause);
}

uint64_t watch_class(uint64_t capacity) {
  uint64_t class;

  // lists of watches have 2, 6, 14, 30, ... words

  class = 0;

  while (capacity > 2) {
    capacity = (capacity - 2) / 2;

    class = class + 1;
  }

  return class;
}

uint64_t* new_watches(uint64_t capacity) {
  uint64_t* list;
  uint64_t class;

  // a list of that capacity: one that was outgrown, if there is one, whose
  // first word is the next such list, or else the next words of a chunk

  if (watch_free == (uint64_t*) 0)
    watch_free = zmalloc(64 * sizeof(uint64_t));

  class = watch_class(capacity);

  list = (uint64_t*) *(watch_free + class);

  if (list != (uint64_t*) 0) {
    *(watch_free + class) = *list;

    return list;
  }

  if (watch_chunk_left < capacity) {
    if (watch_chunk_size < WATCH_CHUNK)
      watch_chunk_size = 2 * watch_chunk_size;

    if (capacity > watch_chunk_size)
      return smalloc(capacity * sizeof(uint64_t));

    watch_chunk      = smalloc(watch_chunk_size * sizeof(uint64_t));
    watch_chunk_left = watch_chunk_size;
  }

  list = watch_chunk;

  watch_chunk      = watch_chunk + capacity;
  watch_chunk_left = watch_chunk_left - capacity;

  return list;
}

void attach(uint64_t literal, uint64_t clause) {
  uint64_t* list;
  uint64_t* bigger;
  uint64_t size;
  uint64_t class;

  // the clause watches the literal: it is looked at when the literal
  // becomes false

  list = (uint64_t*) *(watch_lists + literal);
  size = *(watch_sizes + literal);

  if (size == *(watch_capacities + literal)) {
    bigger = new_watches(2 * size + 2);

    if (size > 0) {
      memcopy(bigger, list, size * sizeof(uint64_t));

      class = watch_class(size);

      *list = *(watch_free + class);

      *(watch_free + class) = (uint64_t) list;
    }

    list = bigger;

    *(watch_capacities + literal) = 2 * size + 2;

    *(watch_lists + literal) = (uint64_t) list;
  }

  *(list + size) = clause;

  *(watch_sizes + literal) = size + 1;
}

uint64_t literal_rank(uint64_t literal) {
  uint64_t value;

  // which literals of a clause to watch: a true one before an open one
  // before a false one, and of the false ones the one of the highest level,
  // which is open again first

  value = literal_value(literal);

  if (value == VALUE_TRUE)
    return number_of_variables + 2;
  else if (value == VALUE_OPEN)
    return number_of_variables + 1;
  else
    return *(variable_levels + literal_variable(literal));
}

uint64_t examine(uint64_t clause) {
  uint64_t first;
  uint64_t last;
  uint64_t i;
  uint64_t best;
  uint64_t literal;
  uint64_t before0;
  uint64_t before1;

  // looks at all literals of a clause, as a region does that has not seen
  // the clause yet; with watch, the two literals to watch become its first

  first = *(clause_starts + clause);
  last  = *(clause_starts + clause + 1);

  clauses_visited = clauses_visited + 1;

  if (first == last)
    return BRACKET_EMPTY;

  before0 = *(clause_literals + first);

  // the best literal first

  best = first;

  i = first + 1;

  while (i < last) {
    if (literal_rank(*(clause_literals + i)) > literal_rank(*(clause_literals + best)))
      best = i;

    i = i + 1;
  }

  literal = *(clause_literals + first);

  *(clause_literals + first) = *(clause_literals + best);
  *(clause_literals + best)  = literal;

  if (first + 1 == last) {
    // one literal: nothing to watch
    literal = *(clause_literals + first);

    if (literal_value(literal) == VALUE_FALSE)
      return BRACKET_EMPTY;
    else if (literal_value(literal) == VALUE_OPEN) {
      bracket_literal = literal;

      return BRACKET_UNIT;
    } else
      return BRACKET_UNDECIDED;
  }

  before1 = *(clause_literals + first + 1);

  if (best == first + 1)
    // the literal that was first is second now
    before1 = before0;

  // the second best literal second

  best = first + 1;

  i = first + 2;

  while (i < last) {
    if (literal_rank(*(clause_literals + i)) > literal_rank(*(clause_literals + best)))
      best = i;

    i = i + 1;
  }

  literal = *(clause_literals + first + 1);

  *(clause_literals + first + 1) = *(clause_literals + best);
  *(clause_literals + best)      = literal;

  if (bracket_watches) {
    // a literal that was watched before stays in its list; lists are
    // cleaned of clauses that watch another literal now when they are used

    if (*(clause_attached + clause) == 0) {
      attach(*(clause_literals + first), clause);
      attach(*(clause_literals + first + 1), clause);

      *(clause_attached + clause) = 1;
    } else {
      // before0 and before1 are not the literals that were watched, only
      // two literals of the clause: attaching once more is harmless
      if (*(clause_literals + first) != before0)
        if (*(clause_literals + first) != before1)
          attach(*(clause_literals + first), clause);

      if (*(clause_literals + first + 1) != before0)
        if (*(clause_literals + first + 1) != before1)
          attach(*(clause_literals + first + 1), clause);
    }
  }

  literal = *(clause_literals + first);

  if (literal_value(literal) == VALUE_FALSE)
    // the best literal is false: all are
    return BRACKET_EMPTY;
  else if (literal_value(literal) == VALUE_OPEN)
    if (literal_value(*(clause_literals + first + 1)) == VALUE_FALSE) {
      bracket_literal = literal;

      return BRACKET_UNIT;
    }

  return BRACKET_UNDECIDED;
}

uint64_t propagate() {
  uint64_t false_literal;
  uint64_t* list;
  uint64_t size;
  uint64_t i;
  uint64_t j;
  uint64_t clause;
  uint64_t first;
  uint64_t last;
  uint64_t other;
  uint64_t k;
  uint64_t found;
  uint64_t empty;

  // unit propagation by two watched literals: a clause is looked at only
  // when one of the two literals it watches becomes false. It then watches
  // another literal that is not false, if there is one; if not, its other
  // watched literal is all that is left of it: true, and the clause is
  // satisfied; open, and the clause implies it; false, and the region is
  // empty. Returns BRACKET_EMPTY, with the clause, or BRACKET_UNDECIDED.

  while (propagated < trail_size) {
    false_literal = negation(*(trail + propagated));

    propagated = propagated + 1;

    list = (uint64_t*) *(watch_lists + false_literal);
    size = *(watch_sizes + false_literal);

    empty = 0;

    i = 0;
    j = 0;

    while (i < size) {
      clause = *(list + i);

      i = i + 1;

      first = *(clause_starts + clause);
      last  = *(clause_starts + clause + 1);

      // the literal is the second of the clause, if the clause watches it;
      // a forgotten clause may have no literals left

      if (*(clause_deleted + clause) == 0)
        if (*(clause_literals + first) == false_literal) {
          *(clause_literals + first)     = *(clause_literals + first + 1);
          *(clause_literals + first + 1) = false_literal;
        }

      if (*(clause_deleted + clause))
        // forgotten: out of the list
        found = 1;
      else if (*(clause_literals + first + 1) != false_literal)
        // the clause watches another literal by now: out of the list
        found = 1;
      else if (empty) {
        // the region is empty already: the rest of the list stays
        *(list + j) = clause;

        j = j + 1;

        found = 1;
      } else
        found = 0;

      if (found == 0) {
        clauses_visited = clauses_visited + 1;

        other = *(clause_literals + first);

        if (literal_value(other) == VALUE_TRUE) {
          *(list + j) = clause;

          j = j + 1;
        } else {
          k = first + 2;

          while (k < last) {
            if (literal_value(*(clause_literals + k)) != VALUE_FALSE) {
              // watch this literal instead
              *(clause_literals + first + 1) = *(clause_literals + k);
              *(clause_literals + k)         = false_literal;

              attach(*(clause_literals + first + 1), clause);

              found = 1;

              k = last;
            } else
              k = k + 1;
          }

          if (found == 0) {
            *(list + j) = clause;

            j = j + 1;

            if (literal_value(other) == VALUE_FALSE) {
              bracket_clause = clause;

              empty = 1;
            } else
              imply_reached(other, clause);
          }
        }
      }
    }

    *(watch_sizes + false_literal) = j;

    if (empty)
      return BRACKET_EMPTY;
  }

  return BRACKET_UNDECIDED;
}

uint64_t is_full() {
  uint64_t clause;
  uint64_t i;
  uint64_t satisfied;

  // every clause that is not forgotten has a true literal

  clause = 0;

  while (clause < number_of_all_clauses) {
    clauses_visited = clauses_visited + 1;

    satisfied = *(clause_deleted + clause);

    i = *(clause_starts + clause);

    while (i < *(clause_starts + clause + 1)) {
      if (literal_value(*(clause_literals + i)) == VALUE_TRUE) {
        satisfied = 1;

        i = *(clause_starts + clause + 1);
      } else
        i = i + 1;
    }

    if (satisfied == 0)
      return 0;

    clause = clause + 1;
  }

  return 1;
}

uint64_t bracket() {
  uint64_t outcome;
  uint64_t clause;

  // the bracket of the region the trail describes; propagation and pure
  // literals make the region smaller, and the ledger and the trace say by
  // how much and why, until the region is empty, full, or left undecided

  brackets_taken = brackets_taken + 1;

  if (bracket_watches) {
    // the clauses that are new to the region are looked at as a whole, the
    // others only where a watched literal became false; without propagate
    // the same, since watching is how a violated clause is found

    clause = bracket_from;

    while (clause < number_of_all_clauses) {
      if (*(clause_deleted + clause) == 0) {
        outcome = examine(clause);

        if (outcome == BRACKET_EMPTY) {
          bracket_clause = clause;

          return BRACKET_EMPTY;
        } else if (outcome == BRACKET_UNIT)
          imply_reached(bracket_literal, clause);
      }

      clause = clause + 1;
    }

    while (1) {
      if (propagate() == BRACKET_EMPTY)
        return BRACKET_EMPTY;

      if (open_variables() == 0)
        return BRACKET_FULL;

      if (reaching)
        // no clause is violated: the variables not reached have values that
        // satisfy all of them, see the corollary of the product in bitr.md
        if (is_reach_decided())
          return BRACKET_FULL;

      if (asking_whether == 0) {
        // a full region counts all its worlds at once
        if (is_full())
          return BRACKET_FULL;
        else
          return BRACKET_UNDECIDED;
      } else if (bracket_pure == 0)
        return BRACKET_UNDECIDED;
      else if (find_pure_literal()) {
        // the half in which the literal is false is not looked at
        enter(ledger_pure, open_variables() - 1);

        trace("p", bracket_literal, 0);

        suppose_literal(bracket_literal);
      } else
        return BRACKET_UNDECIDED;
    }
  }

  while (1) {
    outcome = scan_clauses();

    if (outcome == BRACKET_UNIT)
      imply_by(bracket_literal, bracket_clause);
    else if (outcome == BRACKET_UNDECIDED) {
      if (bracket_pure == 0)
        return outcome;
      else if (asking_whether == 0)
        // pure literals are only right about zero
        return outcome;
      else if (find_pure_literal()) {
        // the half in which the literal is false is not looked at
        enter(ledger_pure, open_variables() - 1);

        trace("p", bracket_literal, 0);

        suppose_literal(bracket_literal);
      } else
        return outcome;
    } else
      return outcome;
  }
}

void learn(uint64_t conflict) {
  uint64_t zeros;
  uint64_t level;
  uint64_t clause;
  uint64_t pivot;
  uint64_t i;
  uint64_t literal;
  uint64_t variable;
  uint64_t pending;
  uint64_t seen;
  uint64_t size;
  uint64_t t;
  uint64_t resolved;

  // the region is empty by the conflict clause, all of whose literals are
  // false. A literal that is false because a clause implied its negation
  // can be replaced by the other literals of that clause, which are false
  // as well: the result follows from the two clauses, by resolution, and
  // also makes the region empty. Replacing the literals of the highest
  // level, last implied first, until one is left, the first unique
  // implication point, gives a clause that makes more regions empty than
  // this one: all in which its literals are false, whatever was assumed
  // since. The clause is remembered; the count is not changed by it.

  level = 0;

  i = *(clause_starts + conflict);

  while (i < *(clause_starts + conflict + 1)) {
    variable = literal_variable(*(clause_literals + i));

    if (*(variable_levels + variable) > level)
      level = *(variable_levels + variable);

    i = i + 1;
  }

  if (level == 0) {
    // nothing was assumed: the formula has no worlds, and nothing to learn
    if (asking_facts)
      explain_conflict(conflict);

    return;
  }

  zeros = 0; // literals false at level 0, kept last if the formula is carried

  pending  = 0; // literals of the highest level still to be replaced
  seen     = 0;
  size     = 1; // the first literal is the implication point
  resolved = 0;

  clause = conflict;
  pivot  = number_of_variables; // no variable

  if (trace_name != (char*) 0)
    *learned_from = conflict;

  t = trail_size;

  while (1) {
    i = *(clause_starts + clause);

    while (i < *(clause_starts + clause + 1)) {
      literal  = *(clause_literals + i);
      variable = literal_variable(literal);

      if (variable != pivot) {
        if (*(variable_seen + variable) == 0) {
          if (*(variable_levels + variable) == 0) {
            // literals implied before anything was assumed are false in all
            // worlds of the question; with carry such a literal stays in the
            // clause, last: the clause then follows from the definitions of
            // gates alone, and is true in every later question
            if (carry_started) {
              *(variable_seen + variable) = 1;

              *(seen_stack + seen) = variable;

              seen = seen + 1;

              *(level_zeros + zeros) = literal;

              zeros = zeros + 1;
            }
          } else {
            *(variable_seen + variable) = 1;

            *(seen_stack + seen) = variable;

            seen = seen + 1;

            if (*(variable_levels + variable) == level)
              pending = pending + 1;
            else {
              *(learned + size) = literal;

              size = size + 1;
            }
          }
        }
      }

      i = i + 1;
    }

    // the literal of the highest level that was made true last

    t = t - 1;

    literal  = *(trail + t);
    variable = literal_variable(literal);

    while (*(variable_seen + variable) * (*(variable_levels + variable) == level) == 0) {
      t = t - 1;

      literal  = *(trail + t);
      variable = literal_variable(literal);
    }

    pending = pending - 1;

    if (pending == 0) {
      // the implication point: its negation is the first literal learned
      *learned = negation(literal);

      i = 0;

      while (i < seen) {
        *(variable_seen + *(seen_stack + i)) = 0;

        // the variables of this conflict are where to split next
        bump(*(seen_stack + i));

        i = i + 1;
      }

      activity_increment = activity_increment + activity_increment / 16 + 1;

      if (resolved == 0)
        // the conflict clause itself: nothing new
        return;

      i = 0;

      while (i < zeros) {
        *(learned + size) = *(level_zeros + i);

        size = size + 1;

        i = i + 1;
      }

      add_clause(learned, size);

      if (carry_started)
        if (size == 1)
          carry_unit(*learned);

      learned_clauses  = learned_clauses + 1;
      learned_literals = learned_literals + size;

      // the glue of the clause: the number of levels its literals are of

      i = 0;

      while (i < size) {
        variable = literal_variable(*(learned + i));

        if (*(level_stamps + *(variable_levels + variable)) != learned_clauses) {
          *(level_stamps + *(variable_levels + variable)) = learned_clauses;

          *(clause_glues + number_of_all_clauses - 1) = *(clause_glues + number_of_all_clauses - 1) + 1;
        }

        i = i + 1;
      }

      remembered_clauses = remembered_clauses + 1;

      if (remembered_clauses > peak_remembered)
        peak_remembered = remembered_clauses;

      remembered_words = remembered_words + size + 1;

      if (remembered_words > peak_words)
        peak_words = remembered_words;

      if (trace_name != (char*) 0) {
        // h for the clauses that the clause to come follows from, and 0:
        // with its literals false, each of them in this order, the reasons
        // first implied first, implies a literal, and the conflict, the
        // last, is violated

        dprintf(trace_fd, "h ");

        i = resolved;

        while (i > 0) {
          dprintf(trace_fd, "%lu ", *(learned_from + i) + 1);

          i = i - 1;
        }

        dprintf(trace_fd, "%lu 0\n", *learned_from + 1);

        // l for a clause learned, its literals, and 0
        dprintf(trace_fd, "l ");

        i = 0;

        while (i < size) {
          print_literal(trace_fd, *(learned + i));

          dprintf(trace_fd, " ");

          i = i + 1;
        }

        dprintf(trace_fd, "0\n");
      }

      if (estimate_jumps)
        if (asking_whether) {
          // back to the highest level of the other literals, where the
          // clause implies its first literal; 0 if it has no others
          jump_level = 0;

          i = 1;

          while (i < size) {
            variable = literal_variable(*(learned + i));

            if (*(variable_levels + variable) > jump_level)
              jump_level = *(variable_levels + variable);

            i = i + 1;
          }

          jumping = 1;
        }

      if (bracket_reduces)
        if (remembered_clauses > reduce_limit)
          forget();

      return;
    }

    // replace it by the other literals of the clause that implied it

    clause = *(variable_reasons + variable) - 1;
    pivot  = variable;

    resolved = resolved + 1;

    if (trace_name != (char*) 0)
      *(learned_from + resolved) = clause;
  }
}

void give_back_literals(uint64_t clause) {
  uint64_t to;
  uint64_t from;
  uint64_t end;

  // the literals of the clauses from this one on that are not forgotten
  // move down over those of the clauses that are, which have none left:
  // a forgotten clause keeps its number, but not its literals

  to = *(clause_starts + clause);

  while (clause < number_of_all_clauses) {
    from = *(clause_starts + clause);
    end  = *(clause_starts + clause + 1);

    *(clause_starts + clause) = to;

    if (*(clause_deleted + clause) == 0)
      while (from < end) {
        *(clause_literals + to) = *(clause_literals + from);

        to   = to + 1;
        from = from + 1;

        clauses_visited = clauses_visited + 1;
      }

    clause = clause + 1;
  }

  *(clause_starts + number_of_all_clauses) = to;
}

void forget() {
  uint64_t clause;
  uint64_t i;
  uint64_t glue;
  uint64_t reason;

  // forgets the learned clauses of more than average glue, but for those
  // that are the reason of a literal on the trail: the bracket gets
  // weaker and stays right, since a learned clause only says what the
  // formula says; a forgotten clause keeps its number

  glue = 0;

  clause = number_of_clauses;

  while (clause < number_of_all_clauses) {
    if (*(clause_deleted + clause) == 0)
      glue = glue + *(clause_glues + clause);

    clause = clause + 1;
  }

  if (forgetting_all)
    // all of them
    glue = 0;
  else
    glue = glue / remembered_clauses;

  // reasons are marked as deleted twice, for the moment

  i = 0;

  while (i < trail_size) {
    reason = *(variable_reasons + literal_variable(*(trail + i)));

    if (reason > number_of_clauses)
      *(clause_deleted + reason - 1) = 2;

    i = i + 1;
  }

  clause = number_of_clauses;

  while (clause < number_of_all_clauses) {
    if (*(clause_deleted + clause) == 2)
      *(clause_deleted + clause) = 0;
    else if (*(clause_deleted + clause) == 0)
      if (*(clause_glues + clause) > glue) {
        *(clause_deleted + clause) = 1;

        remembered_clauses = remembered_clauses - 1;
        forgotten_clauses  = forgotten_clauses + 1;

        remembered_words = remembered_words - (*(clause_starts + clause + 1) - *(clause_starts + clause) + 1);
      }

    clause = clause + 1;
  }

  if (carry_started)
    // the formula of the run lasts as long as the run
    give_back_literals(number_of_clauses);

  // the limit grows by a step and not by a share of itself: the clauses
  // remembered, each watched by two literals, are what an implied literal
  // costs, and must not grow as the empty regions do
  reduce_limit = reduce_limit + REDUCE_STEP;
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// --------------------------- ESTIMATE ----------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

void bump(uint64_t variable) {
  uint64_t v;

  // the activity of a variable: the sum of increments that grow, so that
  // recent conflicts count more; halved for all when it gets large

  *(variable_activities + variable) = *(variable_activities + variable) + activity_increment;

  if (*(heap_positions + variable) != 0)
    heap_up(*(heap_positions + variable) - 1);

  if (*(variable_activities + variable) > two_to_the_power_of(60)) {
    v = 0;

    while (v < number_of_variables) {
      *(variable_activities + v) = *(variable_activities + v) / two_to_the_power_of(30);

      v = v + 1;
    }

    activity_increment = activity_increment / two_to_the_power_of(30) + 1;

    // halving makes activities equal that were not: the order is made again

    heap_make();
  }
}

uint64_t heap_before(uint64_t a, uint64_t b) {
  // whether variable a comes before variable b: more activity, or as much and a lower number

  if (*(variable_activities + a) > *(variable_activities + b))
    return 1;
  else if (*(variable_activities + a) == *(variable_activities + b))
    return variable_order(a) < variable_order(b);
  else
    return 0;
}

void heap_place(uint64_t i, uint64_t variable) {
  *(heap_variables + i) = variable;

  *(heap_positions + variable) = i + 1;
}

void heap_up(uint64_t i) {
  uint64_t variable;
  uint64_t parent;

  variable = *(heap_variables + i);

  while (i > 0) {
    heap_steps = heap_steps + 1;

    parent = (i - 1) / 2;

    if (heap_before(variable, *(heap_variables + parent))) {
      heap_place(i, *(heap_variables + parent));

      i = parent;
    } else {
      heap_place(i, variable);

      return;
    }
  }

  heap_place(0, variable);
}

void heap_down(uint64_t i) {
  uint64_t variable;
  uint64_t child;

  variable = *(heap_variables + i);

  child = 2 * i + 1;

  while (child < heap_size) {
    heap_steps = heap_steps + 1;

    if (child + 1 < heap_size)
      if (heap_before(*(heap_variables + child + 1), *(heap_variables + child)))
        child = child + 1;

    if (heap_before(*(heap_variables + child), variable)) {
      heap_place(i, *(heap_variables + child));

      i = child;

      child = 2 * i + 1;
    } else
      child = heap_size;
  }

  heap_place(i, variable);
}

void heap_insert(uint64_t variable) {
  heap_size = heap_size + 1;

  heap_place(heap_size - 1, variable);

  heap_up(heap_size - 1);
}

void heap_pop() {
  // the top leaves the heap

  *(heap_positions + *heap_variables) = 0;

  heap_size = heap_size - 1;

  if (heap_size > 0) {
    heap_place(0, *(heap_variables + heap_size));

    heap_down(0);
  }
}

void heap_open() {
  uint64_t v;

  // the heap of the variables open now: one assigned now that is opened
  // again enters it then, and one assigned at level 0 is not open again in
  // the question; before the first split all activities are zero, and the
  // heap is the open variables in order

  heap_made = 1;

  v = 0;

  if (reaching)
    while (v < reach_size) {
      if (*(literal_values + 2 * *(reach_variables + v)) == VALUE_OPEN)
        heap_insert(*(reach_variables + v));

      v = v + 1;
    }
  else
    while (v < number_of_variables) {
      if (*(literal_values + 2 * v) == VALUE_OPEN)
        heap_insert(v);

      v = v + 1;
    }
}

void heap_clear() {
  uint64_t i;

  i = 0;

  while (i < heap_size) {
    *(heap_positions + *(heap_variables + i)) = 0;

    i = i + 1;
  }

  heap_size = 0;
}

uint64_t is_reach_decided() {
  // is no variable that the question reaches open? The heap has all that are

  if (heap_made == 0)
    heap_open();

  while (heap_size > 0) {
    if (*(literal_values + 2 * *heap_variables) == VALUE_OPEN)
      return 0;

    heap_pop();
  }

  return 1;
}

void heap_make() {
  uint64_t i;

  i = heap_size / 2;

  while (i > 0) {
    i = i - 1;

    heap_down(i);
  }
}

uint64_t estimate() {
  uint64_t best;
  uint64_t branching;

  // the weakest estimate: the first open variable, true first, which is
  // the order in which babysat goes through the assignments; with branch,
  // the open variable of the most activity, the first of them, as long as
  // the question has looked at no more than its budget of clauses; with
  // phase, first the value the variable had last

  branching = estimate_branches;

  if (branch_gave_up)
    branching = 0;
  else if (asking_whether == 0)
    if (clauses_visited > BRANCH_WORK)
      // counting does not begin again: the order from here on
      branching = 0;

  if (branching) {
    // the open variable of most activity is the top of the heap, once the
    // assigned variables above it are dropped

    if (heap_made == 0)
      heap_open();

    while (*(literal_values + 2 * *heap_variables) != VALUE_OPEN)
      heap_pop();

    best = *heap_variables;

    if (estimate_phases)
      if (*(variable_phases + best) == VALUE_FALSE)
        return 2 * best + 1;

    return 2 * best;
  }

  // the first open variable, from the lowest one that may be open

  while (*(literal_values + 2 * variable_at(first_open)) != VALUE_OPEN)
    first_open = first_open + 1;

  best = variable_at(first_open);

  if (estimate_phases)
    if (*(variable_phases + best) == VALUE_FALSE)
      return 2 * best + 1;

  return 2 * best;
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ------------------------------ CNF ------------------------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t is_choice(uint64_t n) {
  uint64_t p;
  uint64_t q;
  uint64_t a;
  uint64_t b;
  uint64_t c;
  uint64_t d;

  // not (s and a) and not (not s and b) is s ? not a : not b, and so is an
  // exclusive or, where b is not a: the loop needs no variable for the two
  // conjunctions inside. A truth table evaluates every gate.

  if (cnf_chooses == 0)
    return 0;

  if (solving_by_loop == 0)
    return 0;

  if (aig_is_input(n))
    return 0;

  p = *(aig_left + n);
  q = *(aig_right + n);

  if (p % 2 == 0)
    return 0;

  if (q % 2 == 0)
    return 0;

  p = p / 2;
  q = q / 2;

  if (aig_is_input(p))
    return 0;

  if (aig_is_input(q))
    return 0;

  a = *(aig_left + p);
  b = *(aig_right + p);
  c = *(aig_left + q);
  d = *(aig_right + q);

  if (a == aig_not(c)) {
    choice_s = a;
    choice_t = aig_not(b);
    choice_e = aig_not(d);
  } else if (a == aig_not(d)) {
    choice_s = a;
    choice_t = aig_not(b);
    choice_e = aig_not(c);
  } else if (b == aig_not(c)) {
    choice_s = b;
    choice_t = aig_not(a);
    choice_e = aig_not(d);
  } else if (b == aig_not(d)) {
    choice_s = b;
    choice_t = aig_not(a);
    choice_e = aig_not(c);
  } else
    return 0;

  // no clause may have a variable twice, which without fold one could

  if (choice_s / 2 == choice_t / 2)
    return 0;

  if (choice_s / 2 == choice_e / 2)
    return 0;

  return 1;
}

uint64_t choice_clauses() {
  // how many clauses say what the choice found last is, see add_choice

  if (choice_t == choice_e)
    return 2;
  else if (choice_t == aig_not(choice_e))
    return 4;
  else
    return 6;
}

uint64_t add_to_cone(uint64_t top, uint64_t n) {
  // a node not met yet goes on the stack

  if (*(aig_mark + n) != cone_id) {
    *(cone_stack + top) = 2 * n;

    return top + 1;
  }

  return top;
}

uint64_t cnf_build(uint64_t root) {
  // numbers the nodes in the cone of influence of root in post-order, so that
  // every and-node has a higher variable than its children; babysat, which
  // assigns variables in order, then only ever chooses inputs; the children
  // of a choice are the three literals it is made of

  if (aig_mark == (uint64_t*) 0) {
    aig_mark = smalloc(aig_capacity * sizeof(uint64_t));
    aig_var  = smalloc(aig_capacity * sizeof(uint64_t));

    clear_words(aig_mark, 0, aig_nodes);
  }

  if (cone_capacity < aig_nodes) {
    cone_capacity = aig_capacity;

    cone_nodes = smalloc(cone_capacity * sizeof(uint64_t));

    // a node met the first time adds its children to the stack, at most
    cone_stack = smalloc((3 * cone_capacity + 1) * sizeof(uint64_t));
  }

  cone_id = cone_id + 1;

  cone_size = 0;

  return cnf_add(root);
}

uint64_t cnf_add(uint64_t root) {
  uint64_t top;
  uint64_t e;
  uint64_t n;

  // the same with one more root: what is in the cone already keeps its number

  if (root <= AIG_TRUE)
    return cone_size;

  *cone_stack = 2 * (root / 2);

  top = 1;

  while (top > 0) {
    top = top - 1;

    e = *(cone_stack + top);

    n = e / 2;

    if (e % 2) {
      *(cone_nodes + cone_size) = n;

      cone_size = cone_size + 1;

      *(aig_var + n) = cone_size;
    } else if (*(aig_mark + n) != cone_id) {
      *(aig_mark + n) = cone_id;

      *(cone_stack + top) = e + 1;

      top = top + 1;

      if (is_choice(n)) {
        top = add_to_cone(top, choice_s / 2);
        top = add_to_cone(top, choice_t / 2);
        top = add_to_cone(top, choice_e / 2);
      } else if (not(aig_is_input(n))) {
        top = add_to_cone(top, *(aig_left + n) / 2);
        top = add_to_cone(top, *(aig_right + n) / 2);
      }
    }
  }

  return cone_size;
}

void make_cone_values() {
  // the values of the cone in a world, made when there is one to look at

  if (cone_values_capacity < cone_size) {
    cone_values_capacity = cone_capacity;

    cone_values = smalloc((cone_values_capacity + 1) * sizeof(uint64_t));
  }
}

uint64_t cnf_literal(uint64_t l) {
  return 2 * *(aig_var + l / 2) + l % 2;
}

void add_gate(uint64_t v, uint64_t a, uint64_t b) {
  // v <-> a and b, in literals of the loop

  add_two(v + 1, a);
  add_two(v + 1, b);

  add_three(v, negation(a), negation(b));
}

void add_two(uint64_t a, uint64_t b) {
  *cnf_clause       = a;
  *(cnf_clause + 1) = b;

  add_clause(cnf_clause, 2);

  gate_clauses  = gate_clauses + 1;
  gate_literals = gate_literals + 2;
}

void add_three(uint64_t a, uint64_t b, uint64_t c) {
  *cnf_clause       = a;
  *(cnf_clause + 1) = b;
  *(cnf_clause + 2) = c;

  add_clause(cnf_clause, 3);

  gate_clauses  = gate_clauses + 1;
  gate_literals = gate_literals + 3;
}

void add_choice(uint64_t v, uint64_t s, uint64_t t, uint64_t e) {
  // v <-> (s ? t : e), in literals of the loop

  if (t == e) {
    // whatever s is
    add_two(v, negation(t));
    add_two(v + 1, t);

    return;
  }

  add_three(v, negation(s), negation(t));
  add_three(v + 1, negation(s), t);
  add_three(v, s, negation(e));
  add_three(v + 1, s, e);

  if (t != negation(e)) {
    // no exclusive or: where t and e are the same, v is known without s;
    // these two follow from the four, but propagating does not find them

    add_three(v, negation(t), negation(e));
    add_three(v + 1, t, e);
  }
}

void cnf_solver(uint64_t root) {
  uint64_t i;
  uint64_t n;
  uint64_t v;

  // Tseitin encoding of the cone as the formula of the loop; the loop's
  // variables are from 0 on, the cone's from 1 on

  reset_formula(cone_size);

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    v = 2 * *(aig_var + n) - 2;

    if (is_choice(n))
      add_choice(v, cnf_literal(choice_s) - 2, cnf_literal(choice_t) - 2, cnf_literal(choice_e) - 2);
    else if (not(aig_is_input(n)))
      add_gate(v, cnf_literal(*(aig_left + n)) - 2, cnf_literal(*(aig_right + n)) - 2);

    i = i + 1;
  }

  *cnf_clause = cnf_literal(root) - 2;

  add_clause(cnf_clause, 1);

  if (aig_zero != 0)
    if (*(aig_mark + aig_zero / 2) == cone_id) {
      // the input that stands for false is false
      *cnf_clause = cnf_literal(aig_zero + 1) - 2;

      add_clause(cnf_clause, 1);
    }

  end_formula();
}

void cnf_print_literal(uint64_t fd, uint64_t l) {
  if (l % 2)
    dprintf(fd, "-%lu ", l / 2);
  else
    dprintf(fd, "%lu ", l / 2);
}

void cnf_print_clause(uint64_t fd, uint64_t a, uint64_t b, uint64_t c) {
  // a clause of two literals has the second twice

  cnf_print_literal(fd, a);
  cnf_print_literal(fd, b);

  if (b != c)
    cnf_print_literal(fd, c);

  dprintf(fd, "0\n");
}

void cnf_print_choice(uint64_t fd, uint64_t v, uint64_t s, uint64_t t, uint64_t e) {
  if (t == e) {
    cnf_print_clause(fd, v, negation(t), negation(t));
    cnf_print_clause(fd, v + 1, t, t);

    return;
  }

  cnf_print_clause(fd, v, negation(s), negation(t));
  cnf_print_clause(fd, v + 1, negation(s), t);
  cnf_print_clause(fd, v, s, negation(e));
  cnf_print_clause(fd, v + 1, s, e);

  if (t != negation(e)) {
    cnf_print_clause(fd, v, negation(t), negation(e));
    cnf_print_clause(fd, v + 1, t, e);
  }
}

void cnf_dimacs(uint64_t root) {
  uint64_t fd;
  char* name;
  uint64_t clauses;
  uint64_t i;
  uint64_t n;
  uint64_t v;
  uint64_t a;
  uint64_t b;

  // the same encoding as DIMACS CNF file, for babysat and other solvers

  name = string_alloc(MAX_FILENAME_LENGTH);

  sprintf(name, "%s-%lu.cnf", dimacs_prefix, sat_calls);

  fd = open_write_only(name, S_IRUSR_IWUSR_IRGRP_IROTH);

  if (signed_less_than(fd, 0)) {
    printf("%s: could not create %s\n", selfie_name, name);

    exit(EXITCODE_IOERROR);
  }

  clauses = 0;

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    if (is_choice(n))
      clauses = clauses + choice_clauses();
    else if (not(aig_is_input(n)))
      clauses = clauses + 3;

    i = i + 1;
  }

  dprintf(fd, "c generated by bitr from %s\n", model_name);
  // one more clause if the input that stands for false is part of the formula

  i = 0;

  if (aig_zero != 0)
    if (*(aig_mark + aig_zero / 2) == cone_id)
      i = 1;

  dprintf(fd, "p cnf %lu %lu\n", cone_size, clauses + 1 + i);

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    v = 2 * *(aig_var + n);

    if (is_choice(n))
      cnf_print_choice(fd, v, cnf_literal(choice_s), cnf_literal(choice_t), cnf_literal(choice_e));
    else if (not(aig_is_input(n))) {
      a = cnf_literal(*(aig_left + n));
      b = cnf_literal(*(aig_right + n));

      cnf_print_clause(fd, v + 1, a, a);
      cnf_print_clause(fd, v + 1, b, b);
      cnf_print_clause(fd, v, negation(a), negation(b));
    }

    i = i + 1;
  }

  cnf_print_literal(fd, cnf_literal(root));
  dprintf(fd, "0\n");

  if (aig_zero != 0)
    if (*(aig_mark + aig_zero / 2) == cone_id) {
      cnf_print_literal(fd, cnf_literal(aig_zero + 1));
      dprintf(fd, "0\n");
    }

  dimacs_files = dimacs_files + 1;
}

uint64_t aig_model(uint64_t l) {
  uint64_t n;

  // value of a literal in the most recent model: inputs outside of the cone
  // of the solved formula do not matter and are false, and what is no input
  // and not in it, such as a conjunction inside a choice, is evaluated

  n = l / 2;

  if (n == 0)
    return l % 2;

  if (model_is_trivial == 0)
    if (*(aig_mark + n) == cone_id)
      return (*(cone_values + *(aig_var + n)) + l % 2) % 2;

  if (aig_is_input(n))
    return l % 2;

  return aig_evaluate(l);
}

uint64_t table(uint64_t root, uint64_t first) {
  uint64_t world;
  uint64_t worlds;
  uint64_t found;
  uint64_t i;
  uint64_t j;
  uint64_t n;

  // the truth table of a formula over its inputs: every input has every
  // value once, and everything else is evaluated, in the order in which
  // it was built, which is the direction of the formula. Returns the
  // number of rows in which root is true, or 1 at the first such row if
  // that is all that is asked, and leaves the values of that row.

  cnf_build(root);

  table_inputs = 0;

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    if (aig_is_input(n))
      if (2 * n != aig_zero)
        table_inputs = table_inputs + 1;

    i = i + 1;
  }

  if (table_inputs > TABLE_INPUTS) {
    printf("%s: a formula has %lu inputs, a truth table is made for %lu at most\n", selfie_name, table_inputs, TABLE_INPUTS);

    exit(EXITCODE_SYSTEMERROR);
  }

  make_cone_values();

  worlds = two_to_the_power_of(table_inputs);

  found = 0;

  world = 0;

  while (world < worlds) {
    j = 1;

    i = 0;

    while (i < cone_size) {
      n = *(cone_nodes + i);

      if (aig_is_input(n)) {
        if (2 * n == aig_zero)
          // the input that stands for false
          *(cone_values + i + 1) = 0;
        else {
          *(cone_values + i + 1) = (world / j) % 2;

          j = j * 2;
        }
      } else
        *(cone_values + i + 1) = aig_model(*(aig_left + n)) * aig_model(*(aig_right + n));

      i = i + 1;
    }

    table_rows = table_rows + 1;

    // a row is a region of one world, and its work the gates computed
    measure_regions = measure_regions + 1;
    measure_work    = measure_work + cone_size;

    if (aig_model(root)) {
      found = found + 1;

      if (first)
        return 1;
    }

    world = world + 1;
  }

  return found;
}

// -----------------------------------------------------------------
// ----------------------------- CARRY -----------------------------
// -----------------------------------------------------------------

// with carry, the formula of the loop is one for the whole run: a gate is
// a variable from the first question whose cone reaches it, and its three
// clauses are added then; a question is a unit clause that the next
// question takes out again. A clause learned keeps the literals that are
// false only by the question, so it follows from the definitions of gates
// alone and is true in every later question. Off when counting

void carry_extend(uint64_t variables) {
  uint64_t o;
  uint64_t c;

  // the formula of the loop has so many variables and keeps what it had

  o = number_of_variables;

  if (variables > variable_capacity) {
    c = run_size(RUN_VARIABLE, variables);

    watch_lists      = extend_words(watch_lists, 2 * o, 2 * c);
    watch_sizes      = extend_words(watch_sizes, 2 * o, 2 * c);
    watch_capacities = extend_words(watch_capacities, 2 * o, 2 * c);

    literal_values   = extend_words(literal_values, 2 * o, 2 * c);
    variable_levels  = extend_words(variable_levels, o, c);
    variable_reasons = extend_words(variable_reasons, o, c);
    variable_seen    = extend_words(variable_seen, o, c);
    variable_phases  = extend_words(variable_phases, o, c);

    variable_activities = extend_words(variable_activities, o, c);

    heap_variables = extend_words(heap_variables, heap_size, c);
    heap_positions = extend_words(heap_positions, o, c);

    level_stamps = extend_words(level_stamps, o + 1, c + 1);

    // these say nothing from one clause learned to the next

    seen_stack  = smalloc(c * sizeof(uint64_t));
    learned     = smalloc((c + 1) * sizeof(uint64_t));
    level_zeros = smalloc((c + 1) * sizeof(uint64_t));

    if (trace_name != (char*) 0)
      learned_from = smalloc((c + 1) * sizeof(uint64_t));

    carry_order = extend_words(carry_order, o, c);

    model_values = extend_words(model_values, o, c);

    if (bracket_pure)
      literal_occurs = smalloc(2 * c * sizeof(uint64_t));

    trail = extend_words(trail, trail_size, c);

    variable_capacity = c;
  }

  // the new variables are open, with no activity, and watched by no clause

  clear_words(watch_lists, 2 * o, 2 * variables);
  clear_words(watch_sizes, 2 * o, 2 * variables);
  clear_words(watch_capacities, 2 * o, 2 * variables);

  clear_words(literal_values, 2 * o, 2 * variables);
  clear_words(variable_levels, o, variables);
  clear_words(variable_reasons, o, variables);
  clear_words(variable_seen, o, variables);
  clear_words(variable_phases, o, variables);

  clear_words(variable_activities, o, variables);

  clear_words(heap_positions, o, variables);

  clear_words(level_stamps, o + 1, variables + 1);

  clear_words(model_values, o, variables);

  number_of_variables = variables;
}

uint64_t variable_order(uint64_t variable) {
  // the order in which the loop decides, if activities do not: the order of
  // the variables, which is the order of the cone without carry, and with
  // carry the order of the question's cone, and after it the other variables

  if (carry_started)
    return *(carry_order + variable);
  else
    return variable;
}

uint64_t variable_at(uint64_t order) {
  // the variable at that place in the order

  if (carry_started) {
    if (order < cone_size)
      return *(carry_var + *(cone_nodes + order)) - 1;
    else
      return order - cone_size;
  }

  return order;
}

uint64_t carry_literal(uint64_t l) {
  // the literal of the formula of the run for a literal of the graph
  return 2 * (*(carry_var + l / 2) - 1) + l % 2;
}

void carry_unit(uint64_t literal) {
  // a unit learned, true in every question, which every question adds

  if (carry_units == (uint64_t*) 0)
    carry_units = smalloc(CARRY_UNITS * sizeof(uint64_t));

  if (carry_unit_count < CARRY_UNITS) {
    *(carry_units + carry_unit_count) = literal;

    carry_unit_count = carry_unit_count + 1;
  }
}

void carry_solver(uint64_t root) {
  uint64_t i;
  uint64_t n;
  uint64_t v;
  uint64_t first;

  // the question about root in the formula of the run: the gates of its
  // cone that have no variable yet get one, and their clauses

  if (carry_var_capacity < aig_capacity) {
    carry_var = extend_words(carry_var, carry_var_gates, aig_capacity);

    carry_var_capacity = aig_capacity;
  }

  clear_words(carry_var, carry_var_gates, aig_nodes);

  carry_var_gates = aig_nodes;

  if (carry_started == 0) {
    // the memory of the loop, for a formula of no variables yet

    reset_formula(16);

    carry_order  = zmalloc(variable_capacity * sizeof(uint64_t));

    number_of_variables = 0;

    i = 0;

    while (i < 16) {
      *(heap_positions + i) = 0;

      i = i + 1;
    }

    heap_size = 0;

    carry_started = 1;
  }

  // the units of the question before are taken out, but those it learned

  i = carry_question;

  while (i < carry_learned) {
    if (*(clause_starts + i + 1) - *(clause_starts + i) == 1)
      *(clause_deleted + i) = 1;

    i = i + 1;
  }

  carry_new = number_of_all_clauses;

  first = carry_vars;

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    if (*(carry_var + n) == 0) {
      carry_vars = carry_vars + 1;

      *(carry_var + n) = carry_vars;
    }

    i = i + 1;
  }

  carry_extend(carry_vars);

  // the loop decides on every variable of the formula of the run, those
  // outside the cone after it: a clause learned before has literals outside
  // the cone, and implies nothing unless they are decided as well

  i = 0;

  while (i < carry_vars) {
    *(carry_order + i) = cone_size + i;

    i = i + 1;
  }

  i = 0;

  while (i < cone_size) {
    *(carry_order + *(carry_var + *(cone_nodes + i)) - 1) = i;

    i = i + 1;
  }

  // the heap is the variables of the formula, all of them open

  heap_clear();

  i = 0;

  while (i < carry_vars) {
    heap_insert(i);

    i = i + 1;
  }

  heap_made = 1;

  first_open = 0;

  // in the order of the cone, children before their gates

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    if (*(carry_var + n) > first) {
      v = 2 * (*(carry_var + n) - 1);

      if (is_choice(n))
        add_choice(v, carry_literal(choice_s), carry_literal(choice_t), carry_literal(choice_e));
      else if (not(aig_is_input(n)))
        add_gate(v, carry_literal(*(aig_left + n)), carry_literal(*(aig_right + n)));
    }

    i = i + 1;
  }

  if (number_of_clauses == 0)
    // the clauses of the first question are the formula, all after it follows
    end_formula();

  // the units of this question: the question, the input that stands for
  // false, and the units learned before

  carry_question = number_of_all_clauses;

  *cnf_clause = carry_literal(root);

  add_clause(cnf_clause, 1);

  if (aig_zero != 0)
    if (*(carry_var + aig_zero / 2) != 0) {
      *cnf_clause = carry_literal(aig_zero + 1);

      add_clause(cnf_clause, 1);
    }

  i = 0;

  while (i < carry_unit_count) {
    *cnf_clause = *(carry_units + i);

    add_clause(cnf_clause, 1);

    i = i + 1;
  }

  carry_learned = number_of_all_clauses;
}

uint64_t ask_cone(uint64_t root) {
  uint64_t i;
  uint64_t result;

  // the question about root to the loop, on a formula of its cone

  cnf_build(root);

  if (dimacs_prefix != (char*) 0)
    if (or(dimacs_limit == 0, cone_size <= dimacs_limit))
      cnf_dimacs(root);

  if (bracket_watches == 0)
    // the clauses of the questions before are looked at only where they are watched
    carrying = 0;

  if (carrying)
    carry_solver(root);
  else
    cnf_solver(root);

  // the question is whether, whatever was asked before

  i = asking_whether;

  asking_whether = 1;

  result = solve();

  asking_whether = i;

  sat_total_variables = sat_total_variables + number_of_variables;
  sat_total_clauses   = sat_total_clauses + number_of_clauses;
  sat_total_conflicts = sat_total_conflicts + empty_regions;
  sat_total_decisions = sat_total_decisions + undecided_regions;

  measure_question();

  if (number_of_variables > sat_max_variables)
    sat_max_variables = number_of_variables;

  return result;
}

uint64_t ask_in_turn(uint64_t root) {
  uint64_t work;
  uint64_t result;

  // where frames waits for its turn, a question of the bounded check that is
  // still open when the turn of the bounded check is over is given up, and
  // asked again in the next one. A question that has a limit has no turns

  if (question_limit > 0)
    return ask_cone(root);

  while (frames_waiting) {
    work = measure_work - bounded_work;

    if (work < bounded_budget) {
      question_limit = bounded_budget - work;

      result = ask_cone(root);

      question_limit = 0;

      if (question_gave_up == 0)
        return result;

      question_gave_up = 0;
    }

    frames_turn();

    if (frames_decided)
      return 0;
  }

  return ask_cone(root);
}

uint64_t aig_solve(uint64_t root) {
  uint64_t i;
  uint64_t n;
  uint64_t result;

  // is root satisfiable? if so, aig_model gives a model, a new one

  eval_id = eval_id + 1;

  if (root == AIG_FALSE)
    return 0;

  if (frames_decided)
    // the run is at an end, and no answer is looked at any more
    return 0;

  if (root == AIG_TRUE) {
    model_is_trivial = 1;

    return 1;
  }

  model_is_trivial = 0;

  sat_calls = sat_calls + 1;

  if (solving_by_loop == 0)
    return table(root, 1);

  result = ask_in_turn(root);

  if (result == 0)
    return 0;

  // simulate the cone on the inputs of the world found: checks encoding and loop

  make_cone_values();

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    if (aig_is_input(n)) {
      if (carrying)
        *(cone_values + i + 1) = *(model_values + *(carry_var + n) - 1) == VALUE_TRUE;
      else
        *(cone_values + i + 1) = *(model_values + i) == VALUE_TRUE;
    } else if (is_choice(n)) {
      if (aig_model(choice_s))
        *(cone_values + i + 1) = aig_model(choice_t);
      else
        *(cone_values + i + 1) = aig_model(choice_e);
    } else
      *(cone_values + i + 1) = aig_model(*(aig_left + n)) * aig_model(*(aig_right + n));

    i = i + 1;
  }

  if (aig_model(root) == 0) {
    printf("%s: world found by the loop does not satisfy formula\n", selfie_name);

    exit(EXITCODE_SYSTEMERROR);
  }

  return 1;
}

// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~
// -----------------------------------------------------------------
// ------------------------- BOUNDED MODEL CHECKER -----------------
// -----------------------------------------------------------------
// *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~ *~*~

uint64_t width_of(uint64_t* line) {
  return eval_bitvec_size(get_sid(line));
}

uint64_t ask_hash(uint64_t* a) {
  return ((uint64_t) a / sizeof(uint64_t)) % ask_size;
}

void ask_remember(uint64_t* a, uint64_t* answer) {
  uint64_t* words;
  uint64_t* answers;
  uint64_t size;
  uint64_t h;
  uint64_t i;

  if (2 * (words_asked + 1) > ask_size) {
    // twice the table, with all that is in it

    words   = ask_words;
    answers = ask_answers;
    size    = ask_size;

    ask_size = 2 * size;

    if (ask_size == 0)
      ask_size = 1024;

    ask_words   = zmalloc(ask_size * sizeof(uint64_t));
    ask_answers = zmalloc(ask_size * sizeof(uint64_t));

    i = words_asked;

    words_asked = 0;

    while (size > 0) {
      size = size - 1;

      if (*(words + size) != 0)
        ask_remember((uint64_t*) *(words + size), (uint64_t*) *(answers + size));
    }

    words_asked = i;
  }

  h = ask_hash(a);

  while (*(ask_words + h) != 0) {
    h = h + 1;

    if (h == ask_size)
      h = 0;
  }

  *(ask_words + h)   = (uint64_t) a;
  *(ask_answers + h) = (uint64_t) answer;
}

uint64_t* ask(uint64_t* a) {
  uint64_t h;
  uint64_t* c;
  uint64_t* answer;
  uint64_t value;
  uint64_t i;

  // the word a, or the constant that a is in all worlds: a rule of the
  // words that sees nothing by itself and asks the loop instead. The loop
  // is asked for a world, in which a has some value, and then for a world
  // in which a has another; if there is none, a is that value. The answer
  // does not depend on a path, so it is remembered.

  if (bv_is_constant(a))
    return a;

  if (ask_size > 0) {
    h = ask_hash(a);

    while (*(ask_words + h) != 0) {
      if (*(ask_words + h) == (uint64_t) a)
        return (uint64_t*) *(ask_answers + h);

      h = h + 1;

      if (h == ask_size)
        h = 0;
    }
  }

  // the bits of a that are known, and zero where they are not

  value = 0;

  i = *a;

  while (i > 0) {
    i = i - 1;

    value = value * 2;

    if (aig_known(bv_lit(a, i)) == AIG_TRUE)
      value = value + 1;
  }

  answer = a;

  c = bv_constant(value, *a);

  if (aig_solve(aig_not(bv_eq(a, c)))) {
    if (model_is_trivial == 0) {
      // a is not that value in some world: is it always what it is there?

      value = 0;

      i = *a;

      while (i > 0) {
        i = i - 1;

        value = value * 2 + aig_model(bv_lit(a, i));
      }

      c = bv_constant(value, *a);

      if (aig_solve(aig_not(bv_eq(a, c))) == 0)
        answer = c;
    }
  } else
    answer = c;

  ask_remember(a, answer);

  words_asked = words_asked + 1;

  if (answer != a)
    words_answered = words_answered + 1;

  return answer;
}

uint64_t sym_bit(uint64_t* line) {
  // literal of a Boolean line in the current frame, true or false if it is known
  return aig_known(bv_lit((uint64_t*) sym_eval(line), 0));
}

uint64_t state_value(uint64_t* line) {
  uint64_t nid;

  // the value of a state in the frame; one that is open again in the frame
  // is made where it is read first, as an input is

  nid = get_nid(line);

  if (*(sym_states + nid) == 0) {
    if (is_bitvector(get_sid(line)))
      *(sym_states + nid) = (uint64_t) bv_fresh(width_of(line));
    else
      *(sym_states + nid) = arr_base(line, 1);
  }

  return *(sym_states + nid);
}

uint64_t sym_eval(uint64_t* line) {
  uint64_t nid;
  char* op;
  uint64_t value;
  uint64_t c;
  uint64_t* a;
  uint64_t* b;

  // value of a line in the current frame: a bit vector, or an array for
  // lines of array sort; evaluated once per frame, and only if needed,
  // so that the untaken side of a decided choice costs nothing

  nid = get_nid(line);

  if (logging_reads)
    if (get_op(line) == OP_STATE)
      log_read(0, nid);

  if (*(sym_stamps + nid) == sym_frame)
    return *(sym_values + nid);

  op = get_op(line);

  // a line evaluated is work, a bit vector by its bits
  if (is_bitvector(get_sid(line))) {
    if (width_of(line) > SIZEOFUINT64INBITS) {
      // a word is a machine word: a model may have wider ones only where
      // they are never evaluated, as rotor's multiplications of RV32M
      printf("%s: bit vectors of more than 64 bits are not supported, in line %lu\n", selfie_name, get_nid(line));

      exit(EXITCODE_SYSTEMERROR);
    }

    measure_work = measure_work + width_of(line);
  } else
    measure_work = measure_work + 1;

  if (op == OP_STATE)
    value = state_value(line);
  else if (op == OP_INPUT)
    value = (uint64_t) bv_fresh(width_of(line));
  else if (is_constant_op(op))
    value = (uint64_t) bv_constant((uint64_t) get_arg1(line), width_of(line));
  else if (op == OP_ITE) {
    c = decide(sym_bit(get_arg1(line)));

    if (c == AIG_TRUE)
      value = sym_eval(get_arg2(line));
    else if (c == AIG_FALSE)
      value = sym_eval(get_arg3(line));
    else {
      // the arguments in their order, see aig_or_ands
      a = (uint64_t*) sym_eval(get_arg2(line));
      b = (uint64_t*) sym_eval(get_arg3(line));

      if (is_array(get_sid(line)))
        value = arr_ite(c, (uint64_t) a, (uint64_t) b);
      else
        value = (uint64_t) bv_ite(c, a, b);
    }
  } else if (op == OP_READ) {
    c = sym_eval(get_arg1(line));
    a = (uint64_t*) sym_eval(get_arg2(line));

    value = (uint64_t) arr_read(c, a);
  } else if (op == OP_WRITE) {
    c = sym_eval(get_arg1(line));
    a = (uint64_t*) sym_eval(get_arg2(line));
    b = (uint64_t*) sym_eval(get_arg3(line));

    value = arr_write(c, a, b);
  } else if (op == OP_SEXT)
    value = (uint64_t) bv_ext((uint64_t*) sym_eval(get_arg1(line)), (uint64_t) get_arg2(line), 1);
  else if (op == OP_UEXT)
    value = (uint64_t) bv_ext((uint64_t*) sym_eval(get_arg1(line)), (uint64_t) get_arg2(line), 0);
  else if (op == OP_SLICE)
    value = (uint64_t) bv_slice((uint64_t*) sym_eval(get_arg1(line)), (uint64_t) get_arg2(line), (uint64_t) get_arg3(line));
  else if (op == OP_NOT)
    value = (uint64_t) bv_not((uint64_t*) sym_eval(get_arg1(line)));
  else if (op == OP_INC) {
    a = (uint64_t*) sym_eval(get_arg1(line));

    value = (uint64_t) bv_add_normal(a, bv_constant(1, *a));
  } else if (op == OP_DEC) {
    a = (uint64_t*) sym_eval(get_arg1(line));

    value = (uint64_t) bv_add_normal(a, bv_constant(-1, *a));
  } else if (op == OP_NEG)
    value = (uint64_t) bv_neg((uint64_t*) sym_eval(get_arg1(line)));
  else {
    // binary operators; Boolean connectives are decided by their left side if possible

    a = (uint64_t*) sym_eval(get_arg1(line));

    value = 0;

    if (*a == 1) {
      c = bv_lit(a, 0);

      if (deciding)
        c = aig_cofactor(c);

      if (op == OP_AND) {
        if (c == AIG_FALSE)
          value = (uint64_t) a;
      } else if (op == OP_OR) {
        if (c == AIG_TRUE)
          value = (uint64_t) a;
      } else if (op == OP_IMPLIES)
        if (c == AIG_FALSE)
          value = (uint64_t) bv_bool(AIG_TRUE);
    }

    if (value == 0) {
      b = (uint64_t*) sym_eval(get_arg2(line));

      if (op == OP_AND)
        value = (uint64_t) bv_bitwise(a, b, 0);
      else if (op == OP_OR)
        value = (uint64_t) bv_bitwise(a, b, 1);
      else if (op == OP_XOR)
        value = (uint64_t) bv_xor_normal(a, b);
      else if (op == OP_IMPLIES)
        value = (uint64_t) bv_bitwise(bv_not(a), b, 1);
      else if (op == OP_EQ)
        value = (uint64_t) bv_bool(bv_eq(a, b));
      else if (op == OP_NEQ)
        value = (uint64_t) bv_bool(aig_not(bv_eq(a, b)));
      else if (op == OP_UGTE)
        value = (uint64_t) bv_bool(bv_uge(a, b, 0));
      else if (op == OP_ULT)
        value = (uint64_t) bv_bool(aig_not(bv_uge(a, b, 0)));
      else if (op == OP_ULTE)
        value = (uint64_t) bv_bool(bv_uge(b, a, 0));
      else if (op == OP_UGT)
        value = (uint64_t) bv_bool(aig_not(bv_uge(b, a, 0)));
      else if (op == OP_SGTE)
        value = (uint64_t) bv_bool(bv_uge(a, b, 1));
      else if (op == OP_SLT)
        value = (uint64_t) bv_bool(aig_not(bv_uge(a, b, 1)));
      else if (op == OP_SLTE)
        value = (uint64_t) bv_bool(bv_uge(b, a, 1));
      else if (op == OP_SGT)
        value = (uint64_t) bv_bool(aig_not(bv_uge(b, a, 1)));
      else if (op == OP_ADD)
        value = (uint64_t) bv_add_normal(a, b);
      else if (op == OP_SUB)
        value = (uint64_t) bv_sub_normal(a, b);
      else if (op == OP_MUL)
        value = (uint64_t) bv_mul(a, b);
      else if (op == OP_UDIV)
        value = (uint64_t) bv_udivrem(a, b, 0);
      else if (op == OP_UREM)
        value = (uint64_t) bv_udivrem(a, b, 1);
      else if (op == OP_SDIV)
        value = (uint64_t) bv_sdivrem(a, b, 0);
      else if (op == OP_SREM)
        value = (uint64_t) bv_sdivrem(a, b, 1);
      else if (op == OP_SLL)
        value = (uint64_t) bv_shift(a, b, 0);
      else if (op == OP_SRL)
        value = (uint64_t) bv_shift(a, b, 1);
      else if (op == OP_SRA)
        value = (uint64_t) bv_shift(a, b, 2);
      else if (op == OP_CONCAT)
        value = (uint64_t) bv_concat(a, b);
      else {
        printf("%s: operator %s is not supported symbolically\n", selfie_name, op);

        exit(EXITCODE_SYSTEMERROR);
      }
    }
  }

  if (blast_asks)
    if (is_bitvector(get_sid(line)))
      value = (uint64_t) ask((uint64_t*) value);

  *(sym_values + nid) = value;
  *(sym_stamps + nid) = sym_frame;

  return value;
}

void sym_init(uint64_t all_symbolic) {
  uint64_t nid;
  uint64_t* line;

  // the symbolic state starts as the concrete initial state, except for states
  // the model leaves uninitialized and no loader filled: those are free, they
  // are the input; with all_symbolic every state is free

  sym_values  = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_stamps  = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_states  = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_nexts   = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_bases   = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_free    = zmalloc((max_nid + 1) * sizeof(uint64_t));
  bad_lits    = zmalloc((max_nid + 1) * sizeof(uint64_t));

  sym_frame = 1;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE) {
        if (all_symbolic)
          *(sym_free + nid) = 1;
        else
          *(sym_free + nid) = *(uninitialized_states + nid);

        if (is_bitvector(get_sid(line))) {
          if (*(sym_free + nid))
            *(sym_states + nid) = (uint64_t) declared_bits(line, 0, width_of(line));
          else
            *(sym_states + nid) = (uint64_t) bv_constant(get_state(line), width_of(line));

          *(sym_bases + nid) = *(sym_states + nid);
        } else {
          *(sym_states + nid) = arr_base(line, *(sym_free + nid));

          *(sym_bases + nid) = *(sym_states + nid);
        }
      }

    nid = nid + 1;
  }
}

uint64_t bv_model(uint64_t* a) {
  uint64_t i;
  uint64_t value;

  i     = *a;
  value = 0;

  while (i > 0) {
    i = i - 1;

    value = value * 2 + aig_model(bv_lit(a, i));
  }

  return value;
}

uint64_t sym_element_model(uint64_t* state_nid, uint64_t index) {
  uint64_t a;
  uint64_t* elements;
  uint64_t* element;

  // value of an element of a free array state in the model, 0 if never read

  a = *(sym_bases + get_nid(state_nid));

  elements = (uint64_t*) *(arr_z + a);

  element = (uint64_t*) *(elements + index);

  if (element == (uint64_t*) 0)
    return 0;
  else
    return bv_model(element);
}

uint64_t sym_block_model(uint64_t limit) {
  uint64_t nid;
  uint64_t* line;
  uint64_t block;
  uint64_t a;
  uint64_t* elements;
  uint64_t* element;
  uint64_t n;
  uint64_t i;
  uint64_t j;

  // prints the model of all free state read so far, of arrays only if they have
  // at most limit elements unless limit is 0, and returns the literal that is
  // true iff that state has exactly the model's values

  if (world_label == (char*) 0)
    world_label = "witness";

  block = AIG_TRUE;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE)
        if (*(sym_free + nid)) {
          if (is_bitvector(get_sid(line))) {
            element = (uint64_t*) *(sym_bases + nid);

            printf("%s: %s %s = %lu\n", selfie_name, world_label, (char*) get_arg1(line), bv_model(element));

            j = 0;

            while (j < *element) {
              if (aig_model(bv_lit(element, j)))
                block = aig_and(block, bv_lit(element, j));
              else
                block = aig_and(block, aig_not(bv_lit(element, j)));

              j = j + 1;
            }
          } else {
            a = *(sym_bases + nid);

            elements = (uint64_t*) *(arr_z + a);

            n = two_to_the_power_of(*(arr_iw + a));

            i = 0;

            while (i < n) {
              element = (uint64_t*) *(elements + i);

              if (element != (uint64_t*) 0) {
                if (or(limit == 0, n <= limit))
                  printf("%s: %s %s[%lu] = %lu\n", selfie_name, world_label, (char*) get_arg1(line), i, bv_model(element));

                j = 0;

                while (j < *element) {
                  if (aig_model(bv_lit(element, j)))
                    block = aig_and(block, bv_lit(element, j));
                  else
                    block = aig_and(block, aig_not(bv_lit(element, j)));

                  j = j + 1;
                }
              }

              i = i + 1;
            }
          }
        }

    nid = nid + 1;
  }

  return block;
}

void write_witness() {
  uint64_t* buffer_nid;
  uint64_t* tapes_nid;
  uint64_t* ends_nid;
  uint64_t* heads_nid;
  uint64_t fd;
  uint64_t n;
  uint64_t i;
  uint64_t end;
  uint64_t* bytes;
  char* name;

  // the inverse of the input loader: the model of the input buffer, or of
  // the input tape of standard input up to the end of its file, as file

  buffer_nid = find_state("input-buffer");
  tapes_nid  = find_state("input-tapes");

  n = 0;

  bytes = (uint64_t*) 0;

  if (tapes_nid != UNUSED) {
    if (*(sym_free + get_nid(tapes_nid))) {
      ends_nid  = find_state("tape-ends");
      heads_nid = find_state("tape-heads");

      // words per tape, tape 0 is standard input

      n = array_elements(tapes_nid) / array_elements(heads_nid);

      bytes = zmalloc(n * sizeof(uint64_t));

      i = 0;

      while (i < n) {
        *(bytes + i) = sym_element_model(tapes_nid, i);

        i = i + 1;
      }

      n = n * sizeof(uint64_t);

      if (*(sym_free + get_nid(ends_nid))) {
        end = sym_element_model(ends_nid, 0);

        if (end < n)
          n = end;
      }
    }
  } else if (buffer_nid != UNUSED)
    if (*(sym_free + get_nid(buffer_nid))) {
      n = array_elements(buffer_nid);

      bytes = zmalloc(round_up(n, sizeof(uint64_t)));

      i = 0;

      while (i < n) {
        store_character((char*) bytes, i, sym_element_model(buffer_nid, i));

        i = i + 1;
      }
    }

  if (bytes == (uint64_t*) 0) {
    printf("%s: no free input state in %s to write a witness for\n", selfie_name, model_name);

    return;
  }

  name = string_alloc(MAX_FILENAME_LENGTH);

  if (witnesses == 0)
    sprintf(name, "%s", witness_file);
  else
    sprintf(name, "%s.%lu", witness_file, witnesses);

  fd = open_write_only(name, S_IRUSR_IWUSR_IRGRP_IROTH);

  if (signed_less_than(fd, 0)) {
    printf("%s: could not create %s\n", selfie_name, name);

    exit(EXITCODE_IOERROR);
  }

  write(fd, bytes, n);

  printf("%s: %lu bytes of input written into %s\n", selfie_name, n, name);
}

void sym_cases(uint64_t* line, uint64_t guard) {
  uint64_t c;
  uint64_t value;
  uint64_t i;

  // decomposes a bit-vector line into the constants it chooses between, by
  // descending through its choices: guard and value of each case end up in
  // case_guards and case_values; cases_constant is 0 if some case is not
  // a constant or there are too many cases

  if (guard == AIG_FALSE)
    return;

  if (cases_constant == 0)
    return;

  if (get_op(line) == OP_ITE) {
    c = sym_bit(get_arg1(line));

    if (c == AIG_TRUE)
      sym_cases(get_arg2(line), guard);
    else if (c == AIG_FALSE)
      sym_cases(get_arg3(line), guard);
    else {
      sym_cases(get_arg2(line), aig_and(guard, c));
      sym_cases(get_arg3(line), aig_and(guard, aig_not(c)));
    }
  } else {
    value = sym_eval(line);

    cases_visited = cases_visited + 1;

    if (not(bv_is_constant((uint64_t*) value)))
      cases_constant = 0;
    else if (cases_visited > MAX_CASES)
      cases_constant = 0;
    else {
      i = 0;

      while (i < number_of_cases) {
        if (*(case_values + i) == value) {
          // same constant on another way: either way
          *(case_guards + i) = aig_or(*(case_guards + i), guard);

          return;
        }

        i = i + 1;
      }

      *(case_guards + number_of_cases) = guard;
      *(case_values + number_of_cases) = value;

      number_of_cases = number_of_cases + 1;
    }
  }
}

void init_paths() {
  uint64_t nid;
  uint64_t* line;
  uint64_t* states;
  uint64_t i;

  // one path with the initial state; states get slots 0, 1, 2, ...

  state_slots = zmalloc((max_nid + 1) * sizeof(uint64_t));
  slot_nids   = zmalloc((max_nid + 1) * sizeof(uint64_t));

  number_of_slots = 0;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE) {
        *(state_slots + nid) = number_of_slots;

        *(slot_nids + number_of_slots) = nid;

        number_of_slots = number_of_slots + 1;
      }

    nid = nid + 1;
  }

  // a state without next is an input that may have an initial value

  open_slots = zmalloc(number_of_slots * sizeof(uint64_t));

  i = 0;

  while (i < number_of_slots) {
    *(open_slots + i) = 1;

    i = i + 1;
  }

  i = 0;

  while (i < number_of_next_lines) {
    *(open_slots + *(state_slots + get_nid(get_arg1((uint64_t*) *(next_lines + i))))) = 0;

    i = i + 1;
  }

  path_capacity = 64;

  path_guards = zmalloc(path_capacity * sizeof(uint64_t));
  path_states = zmalloc(path_capacity * sizeof(uint64_t));
  next_guards = zmalloc(path_capacity * sizeof(uint64_t));
  next_states = zmalloc(path_capacity * sizeof(uint64_t));

  path_steps = zmalloc(path_capacity * sizeof(uint64_t));
  path_cases = zmalloc(path_capacity * sizeof(uint64_t));
  next_steps = zmalloc(path_capacity * sizeof(uint64_t));
  next_cases = zmalloc(path_capacity * sizeof(uint64_t));

  next_waited = zmalloc(path_capacity * sizeof(uint64_t));

  path_histories = zmalloc(path_capacity * sizeof(uint64_t));
  next_histories = zmalloc(path_capacity * sizeof(uint64_t));

  path_controls = zmalloc(path_capacity * sizeof(uint64_t));

  case_guards = zmalloc((MAX_CASES + 1) * sizeof(uint64_t));
  case_values = zmalloc((MAX_CASES + 1) * sizeof(uint64_t));

  fork_slots  = zmalloc(number_of_slots * sizeof(uint64_t));
  fork_firsts = zmalloc(number_of_slots * sizeof(uint64_t));
  fork_counts = zmalloc(number_of_slots * sizeof(uint64_t));
  fork_guards = zmalloc(number_of_slots * (MAX_CASES + 1) * sizeof(uint64_t));
  fork_values = zmalloc(number_of_slots * (MAX_CASES + 1) * sizeof(uint64_t));

  states = zmalloc(number_of_slots * sizeof(uint64_t));

  i = 0;

  while (i < number_of_slots) {
    *(states + i) = *(sym_states + *(slot_nids + i));

    i = i + 1;
  }

  *path_guards = AIG_TRUE;
  *path_states = (uint64_t) states;

  number_of_paths = 1;
}

void add_next_path(uint64_t guard, uint64_t* states, uint64_t steps, uint64_t* cases) {
  if (number_of_next_paths == path_capacity) {
    path_guards = grow_words(path_guards, path_capacity, 2 * path_capacity);
    path_states = grow_words(path_states, path_capacity, 2 * path_capacity);
    next_guards = grow_words(next_guards, path_capacity, 2 * path_capacity);
    next_states = grow_words(next_states, path_capacity, 2 * path_capacity);

    path_steps = grow_words(path_steps, path_capacity, 2 * path_capacity);
    path_cases = grow_words(path_cases, path_capacity, 2 * path_capacity);
    next_steps = grow_words(next_steps, path_capacity, 2 * path_capacity);
    next_cases = grow_words(next_cases, path_capacity, 2 * path_capacity);

    next_waited = grow_words(next_waited, path_capacity, 2 * path_capacity);

    path_histories = grow_words(path_histories, path_capacity, 2 * path_capacity);
    next_histories = grow_words(next_histories, path_capacity, 2 * path_capacity);

    path_controls = grow_words(path_controls, path_capacity, 2 * path_capacity);

    path_capacity = 2 * path_capacity;
  }

  *(next_guards + number_of_next_paths) = guard;
  *(next_states + number_of_next_paths) = (uint64_t) states;
  *(next_steps + number_of_next_paths)  = steps;
  *(next_cases + number_of_next_paths)  = (uint64_t) cases;

  *(next_waited + number_of_next_paths) = waiting;

  if (loops_name != (char*) 0) {
    if (waiting)
      // the path is where it was
      *(next_histories + number_of_next_paths) = (uint64_t) frame_history;
    else
      *(next_histories + number_of_next_paths) = (uint64_t) new_history(frame_history, states, steps);
  }

  number_of_next_paths = number_of_next_paths + 1;
}

void add_case(uint64_t* cases, uint64_t guard, uint64_t more) {
  uint64_t i;

  // one more case, or more worlds of a case with as many instructions

  if (guard == AIG_FALSE)
    return;

  i = 0;

  while (i < *cases) {
    if (*(cases + 2 * i + 2) == more) {
      *(cases + 2 * i + 1) = aig_or(*(cases + 2 * i + 1), guard);

      return;
    }

    i = i + 1;
  }

  *(cases + 2 * i + 1) = guard;
  *(cases + 2 * i + 2) = more;

  *cases = i + 1;
}

void add_cases(uint64_t* cases, uint64_t guard, uint64_t more, uint64_t* others) {
  uint64_t i;

  // the cases of a path with this guard, which is more instructions ahead

  if (others == (uint64_t*) 0)
    add_case(cases, guard, more);
  else {
    i = 0;

    while (i < *others) {
      add_case(cases, aig_and(guard, *(others + 2 * i + 1)), more + *(others + 2 * i + 2));

      i = i + 1;
    }
  }
}

uint64_t* join_cases(uint64_t g, uint64_t s, uint64_t* c, uint64_t h, uint64_t t, uint64_t* d) {
  uint64_t* cases;
  uint64_t n;

  // steps, in joined_steps, and cases of a path joined from a path with
  // guard g, steps s, and cases c and a path with guard h, steps t, and
  // cases d: in every world of the path exactly one case is true, since
  // the guards are disjoint, and it says how many instructions more than
  // the steps of the path were executed in that world

  joined_steps = s;

  if (c == (uint64_t*) 0)
    if (d == (uint64_t*) 0)
      if (s == t)
        return (uint64_t*) 0;

  if (t < s)
    joined_steps = t;

  n = 2;

  if (c != (uint64_t*) 0)
    n = n + *c;

  if (d != (uint64_t*) 0)
    n = n + *d;

  cases = zmalloc((2 * n + 1) * sizeof(uint64_t));

  add_cases(cases, g, s - joined_steps, c);
  add_cases(cases, h, t - joined_steps, d);

  if (*cases == 0)
    return (uint64_t*) 0;
  else if (*cases == 1) {
    joined_steps = joined_steps + *(cases + 2);

    return (uint64_t*) 0;
  }

  return cases;
}

uint64_t frame_instructions() {
  uint64_t i;

  // the instructions executed in the world of the most recent model at the end of the current frame

  if (frame_cases != (uint64_t*) 0) {
    // a model of its own evaluation
    eval_id = eval_id + 1;

    i = 0;

    while (i < *frame_cases) {
      if (aig_evaluate(*(frame_cases + 2 * i + 1)))
        return frame_steps + *(frame_cases + 2 * i + 2) + 1;

      i = i + 1;
    }

    printf("%s: the world found is in no case of its path\n", selfie_name);

    exit(EXITCODE_SYSTEMERROR);
  }

  return frame_steps + 1;
}

uint64_t control_value(uint64_t p) {
  uint64_t* value;

  // where path p is: the value of the first state that forked, the program counter

  value = (uint64_t*) *((uint64_t*) *(path_states + p) + control_slot);

  if (bv_is_constant(value))
    return bv_value(value);
  else
    return 0;
}

void set_controls() {
  uint64_t p;

  // where each path is

  p = 0;

  while (p < number_of_paths) {
    *(path_controls + p) = control_value(p);

    p = p + 1;
  }
}

uint64_t path_waiting(uint64_t p) {
  uint64_t q;

  // a path waits for a path that is behind it, to be joined with it when
  // it arrives, but not for long: only while the instructions executed on
  // that path are no more than its own and a few. A path in a loop or in
  // a recursion is not waited for, and every path gets to the bound.

  q = 0;

  while (q < number_of_paths) {
    if (*(path_controls + q) < *(path_controls + p))
      if (*(path_steps + q) <= *(path_steps + p) + WAIT_STEPS)
        return 1;

    q = q + 1;
  }

  return 0;
}

void check_lemma(uint64_t* line, uint64_t guard) {
  uint64_t nid;
  uint64_t violated;

  // a constraint as a lemma: it is to hold in all worlds, so a world of the
  // path that violates it refutes it, and is printed, once per lemma. The
  // world is taken out of the path all the same, as a constraint does.

  nid = get_nid(line);

  if (lemma_violated == (uint64_t*) 0)
    lemma_violated = zmalloc((max_nid + 1) * sizeof(uint64_t));

  if (*(lemma_violated + nid) == 0) {
    *(lemma_violated + nid) = 1;

    number_of_lemmas = number_of_lemmas + 1;
  }

  if (*(lemma_violated + nid) == 2)
    return;

  violated = aig_and(guard, aig_not(sym_bit(get_arg1(line))));

  if (violated != AIG_FALSE)
    if (aig_solve(violated)) {
      *(lemma_violated + nid) = 2;

      violated_lemmas = violated_lemmas + 1;

      printf("%s: lemma %s violated after %lu instructions\n", selfie_name, (char*) get_arg2(line), frame_instructions());

      world_label = "lemma world";

      sym_block_model(16);

      world_label = "witness";
    }
}

void print_lemmas() {
  if (checking_lemmas) {
    if (stopped_at_first)
      printf("%s: %lu of %lu lemmas hold in the worlds looked at before a bad state was found\n", selfie_name,
        number_of_lemmas - violated_lemmas, number_of_lemmas);
    else if (max_steps > 0)
      printf("%s: %lu of %lu lemmas hold in all worlds for %lu instructions\n", selfie_name,
        number_of_lemmas - violated_lemmas, number_of_lemmas, max_steps);
    else
      printf("%s: %lu of %lu lemmas hold in all worlds\n", selfie_name,
        number_of_lemmas - violated_lemmas, number_of_lemmas);
  }
}

uint64_t* new_history(uint64_t* parent, uint64_t* states, uint64_t steps) {
  uint64_t* history;
  uint64_t* value;

  history = smalloc(6 * sizeof(uint64_t));

  value = (uint64_t*) *(states + loops_slot);

  *history       = (uint64_t) parent;
  *(history + 2) = (uint64_t) states;
  *(history + 3) = steps;
  *(history + 4) = 0;
  *(history + 5) = 0;

  if (bv_is_constant(value))
    *(history + 1) = bv_value(value);
  else
    // where the path is, is not known: no value that a path is at again
    *(history + 1) = -1;

  return history;
}

void print_written(uint64_t* states, uint64_t* before) {
  uint64_t i;
  uint64_t slot;
  uint64_t* index;
  uint64_t* was;
  uint64_t* is;
  char* name;

  // the words that were written from before to states, and what they were
  // and are, where that is one value in all worlds of the path

  i = 0;

  while (i < number_of_cut_words) {
    slot = *(cut_slots + i);

    name = (char*) get_arg1(line_of_nid(*(slot_nids + slot)));

    index = (uint64_t*) *(cut_indices + i);

    if (index == (uint64_t*) 0) {
      was = (uint64_t*) *(before + slot);
      is  = (uint64_t*) *(states + slot);

      printf("%s: loop:   %s", selfie_name, name);
    } else {
      was = arr_read(*(before + slot), index);
      is  = arr_read(*(states + slot), index);

      printf("%s: loop:   %s[%lu]", selfie_name, name, bv_value(index));
    }

    if (bv_is_constant(was))
      printf(", was %lu", bv_value(was));
    else
      printf(", was not one value");

    if (bv_is_constant(is))
      printf(", is %lu\n", bv_value(is));
    else
      printf(", is not one value\n");

    i = i + 1;
  }
}

void keep_reads(uint64_t first) {
  uint64_t* reads;
  uint64_t i;

  // what the step that was just taken read is kept with the histories of
  // the paths that it led to, the paths of the next frame from first on

  reads = smalloc((2 * number_of_reads + 1) * sizeof(uint64_t));

  *reads = number_of_reads;

  i = 0;

  while (i < 2 * number_of_reads) {
    *(reads + 1 + i) = *(read_log + i);

    i = i + 1;
  }

  while (first < number_of_next_paths) {
    if (*(next_histories + first) != 0)
      *((uint64_t*) *(next_histories + first) + 5) = (uint64_t) reads;

    first = first + 1;
  }
}

void print_read(uint64_t* history, uint64_t* before) {
  uint64_t* states;
  uint64_t* reads;
  uint64_t* value;
  uint64_t* index;
  uint64_t* line;
  uint64_t a;
  uint64_t slot;
  uint64_t i;
  uint64_t j;
  uint64_t known;
  uint64_t said;
  uint64_t first;
  uint64_t number;

  // the words that were read since before and not written, and are not one
  // value in all worlds of the path: what a pass depends on that is not
  // known, such as the bound of a loop. They are entered behind the words
  // written, so that each is said once.

  states = (uint64_t*) *(history + 2);

  first = number_of_cut_words;

  said = 0;

  while (history != before) {
    reads = (uint64_t*) *(history + 5);

    number = 0;

    if (reads != (uint64_t*) 0)
      number = *reads;

    i = 0;

    while (i < number) {
      a = *(reads + 1 + 2 * i);

      index = (uint64_t*) 0;

      known = 1;

      if (a == 0) {
        // a bit-vector state
        slot = *(state_slots + *(reads + 2 + 2 * i));

        value = (uint64_t*) *(states + slot);

        if (slot == loops_slot)
          known = 0;
        else if (not(is_bitvector(get_sid(line_of_nid(*(slot_nids + slot))))))
          // an array state as a whole: its elements are read one by one
          known = 0;
      } else {
        index = (uint64_t*) *(reads + 2 + 2 * i);

        // the state that the array is: at the bottom of its writes

        while (*(arr_kind + a) != ARR_BASE) {
          if (*(arr_kind + a) == ARR_WRITE)
            a = *(arr_x + a);
          else
            a = *(arr_y + a);
        }

        slot = 0;

        if (*(arr_y + a) == 2)
          // an array of values that is no state
          known = 0;
        else if (not(bv_is_constant(index)))
          known = 0;
        else {
          line = (uint64_t*) *(arr_x + a);

          slot = *(state_slots + get_nid(line));

          value = arr_read(*(states + slot), index);
        }
      }

      if (known)
        if (bv_is_constant(value))
          known = 0;

      j = 0;

      while (j < number_of_cut_words) {
        if (*(cut_slots + j) == slot)
          if (*(cut_indices + j) == (uint64_t) index)
            known = 0;

        j = j + 1;
      }

      if (known)
        if (number_of_cut_words < CUT_WORDS) {
          *(cut_slots + number_of_cut_words)   = slot;
          *(cut_indices + number_of_cut_words) = (uint64_t) index;

          number_of_cut_words = number_of_cut_words + 1;

          if (said == 0) {
            printf("%s: loop: and read, of what is not one value and was not written,\n", selfie_name);

            said = 1;
          }

          if (index == (uint64_t*) 0)
            printf("%s: loop:   %s\n", selfie_name, (char*) get_arg1(line_of_nid(*(slot_nids + slot))));
          else
            printf("%s: loop:   %s[%lu]\n", selfie_name, (char*) get_arg1(line_of_nid(*(slot_nids + slot))), bv_value(index));
        }

      i = i + 1;
    }

    history = (uint64_t*) *history;
  }

  number_of_cut_words = first;
}

void report_loop(uint64_t p) {
  uint64_t said;
  uint64_t* history;
  uint64_t* before;
  uint64_t* states;
  uint64_t* word;
  uint64_t value;
  uint64_t i;

  // path p is about to take a step: was it where it is before?

  history = (uint64_t*) *(path_histories + p);

  if (history == (uint64_t*) 0)
    return;

  // where the path is, is said by its state now: a path that came from a
  // fork has the value of its case only after its history was begun

  word = (uint64_t*) *((uint64_t*) *(history + 2) + loops_slot);

  if (bv_is_constant(word))
    *(history + 1) = bv_value(word);
  else
    *(history + 1) = -1;

  value = *(history + 1);

  if (value == (uint64_t) -1)
    return;

  before = (uint64_t*) *history;

  while (before != (uint64_t*) 0) {
    if (*(before + 1) == value) {
      *(history + 4) = 1;

      // once for a value, and once more for a pass after that, which tells
      // apart what one pass does not: twice from plus one

      said = 0;

      i = 0;

      while (i < number_of_loops) {
        if (*(loops_said + i) == value) {
          if (*(loops_twice + i))
            return;

          said = i + 1;
        }

        i = i + 1;
      }

      if (said == 0) {
        // said first only where the path was not at a value again the step
        // before, which is the first of the values of a loop

        if (*history != 0)
          if (*((uint64_t*) *history + 4))
            return;

        if (number_of_loops == LOOPS)
          return;
      }

      states = (uint64_t*) *(history + 2);

      number_of_cut_words = 0;

      i = cut_writes(states, (uint64_t*) *(before + 2), 1);

      if (i)
        if (number_of_cut_words == 0)
          // nothing was written: the path did not go anywhere
          return;

      if (said == 0) {
        *(loops_said + number_of_loops) = value;

        number_of_loops = number_of_loops + 1;

        printf("%s: loop: a path is at %s = %lu (0x%lX) again, %lu instructions after it was there, and wrote\n", selfie_name,
          loops_name, value, value, *(history + 3) - *(before + 3));
      } else {
        *(loops_twice + said - 1) = 1;

        printf("%s: loop: a path is at %s = %lu (0x%lX) once more, %lu instructions after it was there, and wrote\n", selfie_name,
          loops_name, value, value, *(history + 3) - *(before + 3));
      }

      print_written(states, (uint64_t*) *(before + 2));

      print_read(history, before);

      if (i == 0)
        printf("%s: loop:   and more, at an index that is not one value, or in a state that was joined\n", selfie_name);

      number_of_cut_words = 0;

      return;
    }

    before = (uint64_t*) *before;
  }
}

void add_cut(uint64_t value) {
  if (cuts_value == (uint64_t*) 0) {
    cuts_value   = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_phase   = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_states  = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_any     = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_slots   = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_indices = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_words   = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_count   = zmalloc(MAX_CUTS * sizeof(uint64_t));
    cuts_passes  = zmalloc(MAX_CUTS * sizeof(uint64_t));
  }

  if (number_of_cuts == MAX_CUTS) {
    printf("%s: more than %lu cuts\n", selfie_name, MAX_CUTS);

    exit(EXITCODE_BADARGUMENTS);
  }

  *(cuts_value + number_of_cuts) = value;

  *(cuts_slots + number_of_cuts)   = (uint64_t) zmalloc(CUT_WORDS * sizeof(uint64_t));
  *(cuts_indices + number_of_cuts) = (uint64_t) zmalloc(CUT_WORDS * sizeof(uint64_t));
  *(cuts_words + number_of_cuts)   = (uint64_t) zmalloc(CUT_WORDS * sizeof(uint64_t));

  number_of_cuts = number_of_cuts + 1;
}

void select_cut(uint64_t c) {
  current_cut = c;

  cut_value  = *(cuts_value + c);
  cut_phase  = *(cuts_phase + c);
  cut_states = (uint64_t*) *(cuts_states + c);
  any_states = (uint64_t*) *(cuts_any + c);

  cut_slots   = (uint64_t*) *(cuts_slots + c);
  cut_indices = (uint64_t*) *(cuts_indices + c);
  cut_words   = (uint64_t*) *(cuts_words + c);

  number_of_cut_words = *(cuts_count + c);
}

void store_cut() {
  *(cuts_phase + current_cut)  = cut_phase;
  *(cuts_states + current_cut) = (uint64_t) cut_states;
  *(cuts_any + current_cut)    = (uint64_t) any_states;
  *(cuts_count + current_cut)  = number_of_cut_words;
}

uint64_t at_cut(uint64_t* states) {
  uint64_t* value;
  uint64_t c;

  // the cut that the state is at, plus one, or 0

  value = (uint64_t*) *(states + cut_slot);

  if (bv_is_constant(value)) {
    c = 0;

    while (c < number_of_cuts) {
      if (bv_value(value) == *(cuts_value + c))
        return c + 1;

      c = c + 1;
    }
  }

  return 0;
}

uint64_t cut_writes(uint64_t* states, uint64_t* before, uint64_t adding) {
  uint64_t slot;
  uint64_t a;
  uint64_t i;
  uint64_t known;

  // the words in which states differs from before: a bit-vector state that
  // is another word, and an element of an array state that was written
  // since, which is at the end of the list of writes that the array is.
  // With adding, they are the words that a pass writes; without, returns
  // 0 if one of them is not among these. Returns 0 as well if it cannot be
  // said which words were written: at an index that is not a constant, or
  // in an array that was joined.

  slot = 0;

  while (slot < number_of_slots) {
    if (slot != cut_slot) {
      if (is_bitvector(get_sid(line_of_nid(*(slot_nids + slot))))) {
        if (*(states + slot) != *(before + slot)) {
          known = 0;

          i = 0;

          while (i < number_of_cut_words) {
            if (*(cut_slots + i) == slot)
              known = 1;

            i = i + 1;
          }

          if (known == 0) {
            if (adding == 0)
              return 0;

            if (number_of_cut_words == CUT_WORDS)
              return 0;

            *(cut_slots + number_of_cut_words)   = slot;
            *(cut_indices + number_of_cut_words) = 0;

            number_of_cut_words = number_of_cut_words + 1;
          }
        }
      } else {
        a = *(states + slot);

        while (a > *(before + slot)) {
          if (*(arr_kind + a) != ARR_WRITE)
            return 0;

          if (not(bv_is_constant((uint64_t*) *(arr_y + a))))
            return 0;

          known = 0;

          i = 0;

          while (i < number_of_cut_words) {
            if (*(cut_slots + i) == slot)
              if (*(cut_indices + i) == *(arr_y + a))
                known = 1;

            i = i + 1;
          }

          if (known == 0) {
            if (adding == 0)
              return 0;

            if (number_of_cut_words == CUT_WORDS)
              return 0;

            *(cut_slots + number_of_cut_words)   = slot;
            *(cut_indices + number_of_cut_words) = *(arr_y + a);

            number_of_cut_words = number_of_cut_words + 1;
          }

          a = *(arr_x + a);
        }
      }
    }

    slot = slot + 1;
  }

  return 1;
}

uint64_t* cut_havoc(uint64_t* states) {
  uint64_t* any;
  uint64_t* word;
  uint64_t slot;
  uint64_t i;

  // the state with every word that a pass writes replaced by a word that
  // is not known: an input that is no bit of a world

  any = zmalloc(number_of_slots * sizeof(uint64_t));

  i = 0;

  while (i < number_of_slots) {
    *(any + i) = *(states + i);

    i = i + 1;
  }

  i = 0;

  while (i < number_of_cut_words) {
    slot = *(cut_slots + i);

    if (*(cut_indices + i) == 0) {
      word = bv_fresh(*((uint64_t*) *(states + slot)));

      *(any + slot) = (uint64_t) word;
    } else {
      word = bv_fresh(*(arr_ew + *(any + slot)));

      *(any + slot) = arr_write(*(any + slot), (uint64_t*) *(cut_indices + i), word);
    }

    *(cut_words + i) = (uint64_t) word;

    i = i + 1;
  }

  return any;
}

void cut_arrival(uint64_t p) {
  uint64_t* states;
  uint64_t c;
  uint64_t grows;

  // path p is about to take a step: is it at a cut, and for which time

  cut_step = 0;

  if (number_of_cuts == 0)
    return;

  states = (uint64_t*) *(path_states + p);

  c = at_cut(states);

  if (c == 0)
    return;

  select_cut(c - 1);

  if (cut_phase == CUT_BEFORE) {
    // the first time: the lemmas are to hold, and the state is kept
    cut_states = states;

    cut_phase = CUT_ONCE;
    cut_step  = CUT_BASE;
  } else if (cut_phase == CUT_ONCE) {
    // again, after a pass: the lemmas are to hold, then the words that the
    // pass wrote are any words, and the lemmas are supposed

    if (cut_writes(states, cut_states, 1)) {
      // the lemmas are checked here on the state as it is, in a step of its own
      cut_step = CUT_CHECK;

      path_step(*(path_guards + p), states, *(path_steps + p), (uint64_t*) *(path_cases + p));

      any_states = cut_havoc(states);

      *(path_states + p) = (uint64_t) any_states;

      cut_phase = CUT_SUPPOSE;
      cut_step  = CUT_ANY;

      cut_origin = c;

      printf("%s: at %s = %lu a pass writes %lu words: from here on they are any that the lemmas allow\n", selfie_name,
        cut_name, cut_value, number_of_cut_words);
    } else {
      cut_phase = CUT_FAILED;

      printf("%s: at %s = %lu it cannot be said which words a pass writes: the loop is unrolled\n", selfie_name, cut_name, cut_value);
    }
  } else if (cut_phase == CUT_SUPPOSE) {
    // once more, from a state that the lemmas allow: do they hold again?

    *(cuts_passes + current_cut) = *(cuts_passes + current_cut) + 1;

    cut_passes = cut_passes + 1;

    grows = number_of_cut_words;

    if (cut_writes(states, any_states, 0))
      // and the path is at an end
      cut_step = CUT_AGAIN;
    else {
      // the state differs from the one that paths went on from here in a
      // word that is not one of the words of this cut, as it does when a
      // loop around this one has written it: the lemmas are checked, and
      // the path goes on from here with that word any word as well

      cut_step = CUT_AGAIN;

      path_step(*(path_guards + p), states, *(path_steps + p), (uint64_t*) *(path_cases + p));

      if (cut_writes(states, any_states, 1)) {
        any_states = cut_havoc(states);

        *(path_states + p) = (uint64_t) any_states;

        cut_step = CUT_ANY;

        cut_origin = c;

        printf("%s: at %s = %lu %lu more words are written by a loop around it: they are any that the lemmas allow as well\n", selfie_name,
          cut_name, cut_value, number_of_cut_words - grows);
      } else {
        cut_phase = CUT_FAILED;

        cut_step = 0;

        printf("%s: at %s = %lu it cannot be said which words are written: no proof by this cut\n", selfie_name, cut_name, cut_value);
      }
    }
  }

  store_cut();
}

void print_supposed() {
  uint64_t i;
  uint64_t slot;
  uint64_t n;
  uint64_t* slots;
  uint64_t* indices;
  uint64_t* words;

  // the state that the lemmas allowed and that the paths at hand went on
  // from, by the words that were supposed at its cut, in the world found

  if (cut_origin == 0)
    return;

  slots   = (uint64_t*) *(cuts_slots + cut_origin - 1);
  indices = (uint64_t*) *(cuts_indices + cut_origin - 1);
  words   = (uint64_t*) *(cuts_words + cut_origin - 1);

  n = *(cuts_count + cut_origin - 1);

  if (cut_origin - 1 == current_cut)
    n = number_of_cut_words;

  i = 0;

  while (i < n) {
    slot = *(slots + i);

    if (*(indices + i) == 0)
      printf("%s: state %s = %lu\n", selfie_name, (char*) get_arg1(line_of_nid(*(slot_nids + slot))), bv_model((uint64_t*) *(words + i)));
    else
      printf("%s: state %s[%lu] = %lu\n", selfie_name, (char*) get_arg1(line_of_nid(*(slot_nids + slot))),
        bv_value((uint64_t*) *(indices + i)), bv_model((uint64_t*) *(words + i)));

    i = i + 1;
  }
}

void check_kept(uint64_t* line, uint64_t guard) {
  uint64_t violated;

  // after a pass from any state that the lemmas allow: a state in which a
  // lemma does not hold again says that the lemmas are not kept, and is
  // printed, by the words that were supposed at the cut the pass began at

  if (cut_origin == 0)
    return;

  violated = aig_and(guard, aig_not(sym_bit(get_arg1(line))));

  if (violated != AIG_FALSE)
    if (aig_solve(violated)) {
      cut_not_kept = cut_not_kept + 1;

      cut_kept_at = cut_value;

      printf("%s: lemma %s is not kept by a pass from %s = %lu, beginning with\n", selfie_name, (char*) get_arg2(line),
        cut_name, *(cuts_value + cut_origin - 1));

      print_supposed();
    }
}

void print_cut() {
  uint64_t c;
  uint64_t supposed;

  if (number_of_cuts == 0)
    return;

  supposed = 0;

  c = 0;

  while (c < number_of_cuts) {
    if (*(cuts_phase + c) == CUT_BEFORE)
      printf("%s: no path came to %s = %lu\n", selfie_name, cut_name, *(cuts_value + c));
    else if (*(cuts_phase + c) == CUT_ONCE)
      printf("%s: no path came to %s = %lu twice\n", selfie_name, cut_name, *(cuts_value + c));
    else if (*(cuts_phase + c) == CUT_SUPPOSE)
      supposed = supposed + 1;

    c = c + 1;
  }

  if (supposed == 0)
    return;

  if (violated_lemmas > 0)
    printf("%s: a lemma does not hold when the loop is first at %s = %lu: no proof by this cut\n", selfie_name, cut_name, cut_base_at);
  else if (cut_not_kept > 0)
    printf("%s: the lemmas are not kept by the loop at %s = %lu: no proof by this cut\n", selfie_name, cut_name, cut_kept_at);
  else if (cut_possible)
    printf("%s: the lemmas allow a state at %s = %lu from which a bad state is reached: they say too little, or a run reaches it\n", selfie_name, cut_name, cut_from);
  else if (bound_paths > 0)
    printf("%s: the lemmas are kept on the %lu paths that came to a cut again, and %lu paths are at the bound\n", selfie_name,
      cut_passes, bound_paths);
  else {
    c = 0;

    while (c < number_of_cuts) {
      if (*(cuts_phase + c) == CUT_SUPPOSE)
        printf("%s: the lemmas hold at %s = %lu and are kept by a pass, on %lu paths, and no bad state is reached:\n", selfie_name,
          cut_name, *(cuts_value + c), *(cuts_passes + c));

      c = c + 1;
    }

    if (supposed == 1)
      printf("%s: none is, however often the loop is passed\n", selfie_name);
    else
      printf("%s: none is, however often the loops are passed\n", selfie_name);
  }
}

void print_goal(uint64_t p, uint64_t open, uint64_t* worlds) {
  uint64_t* value;

  // a goal is the worlds of a path that are at the bound: what a run that
  // stops there has not decided. It is said by how many they are, if they
  // are counted, where they are, by the value of the first state that
  // forked, and by one of them, which can be run

  number_of_goals = number_of_goals + 1;

  printf("%s: goal %lu: ", selfie_name, number_of_goals);

  if (worlds != (uint64_t*) 0) {
    print_count(worlds);

    printf(" ");
  }

  printf("worlds at the bound of %lu instructions", max_steps);

  if (forked_paths > 0) {
    value = (uint64_t*) *((uint64_t*) *(path_states + p) + control_slot);

    if (bv_is_constant(value))
      printf(", with %s = 0x%lX", (char*) get_arg1(line_of_nid(*(slot_nids + control_slot))), bv_value(value));
  }

  printf("\n");

  if (aig_solve(open)) {
    world_label = "goal world";

    sym_block_model(16);

    world_label = "witness";
  }
}

uint64_t path_before_bound(uint64_t p) {
  uint64_t* worlds;
  uint64_t guard;
  uint64_t steps;
  uint64_t* cases;
  uint64_t* before;
  uint64_t open;
  uint64_t more;
  uint64_t i;

  // the guard of the worlds of path p that have not reached the bound; the
  // others are open, they may still reach a bad state

  guard = *(path_guards + p);
  steps = *(path_steps + p);
  cases = (uint64_t*) *(path_cases + p);

  more = 0;

  if (cases == (uint64_t*) 0) {
    open = AIG_FALSE;

    if (max_steps > 0)
      if (steps >= max_steps) {
        open = guard;

        guard = AIG_FALSE;
      }
  } else {
    // the cases are shared with other paths: the ones before the bound are a new list

    before = zmalloc((2 * *cases + 1) * sizeof(uint64_t));

    open = AIG_FALSE;

    i = 0;

    while (i < *cases) {
      if (and(max_steps > 0, steps + *(cases + 2 * i + 2) >= max_steps))
        open = aig_or(open, *(cases + 2 * i + 1));
      else {
        add_case(before, *(cases + 2 * i + 1), *(cases + 2 * i + 2));

        if (*(cases + 2 * i + 2) > more)
          more = *(cases + 2 * i + 2);
      }

      i = i + 1;
    }

    if (open != AIG_FALSE) {
      open = aig_and(guard, open);

      *(path_cases + p) = (uint64_t) before;

      if (*before == 0)
        guard = AIG_FALSE;
      else {
        guard = aig_and(guard, aig_not(open));

        if (not(aig_solve(guard)))
          guard = AIG_FALSE;
      }
    }
  }

  if (open != AIG_FALSE) {
    bound_paths = bound_paths + 1;

    worlds = (uint64_t*) 0;

    if (counting_paths) {
      worlds = count_formula(open, paths_open);

      count_add(path_open, worlds);
    }

    if (reporting_goals)
      print_goal(p, open, worlds);
  }

  if (guard != AIG_FALSE)
    if (steps + more > last_step)
      last_step = steps + more;

  return guard;
}

uint64_t same_known_elements(uint64_t a, uint64_t b) {
  uint64_t* index;
  uint64_t* x;
  uint64_t* y;
  uint64_t i;

  // do the arrays a and b have the same element wherever one of them has a constant?

  // from the lowest element on: in a register file, the return address and
  // the stack pointer, in which paths in different calls differ, come first

  i = 0;

  while (i < two_to_the_power_of(*(arr_iw + a))) {
    index = bv_constant(i, *(arr_iw + a));

    x = arr_read(a, index);
    y = arr_read(b, index);

    if (x != y) {
      if (bv_is_constant(x))
        return 0;
      else if (bv_is_constant(y))
        return 0;
    }

    i = i + 1;
  }

  return 1;
}

void join_paths() {
  uint64_t i;
  uint64_t j;
  uint64_t kept;
  uint64_t slot;
  uint64_t same;
  uint64_t guard;
  uint64_t* states;
  uint64_t* others;

  // paths of the next frame, whatever the instructions executed on them,
  // that have the same value in every bit-vector
  // state, such as the program counter, and in every element of a small
  // array state, such as a register, that is known on one of them, differ
  // only in data: they become one path, on which an array is the array of
  // the one path where that path's guard is true and the array of the
  // other where it is not. The worlds of the path are the worlds of both.
  // Joining makes no known word unknown, except in large arrays, memory,
  // which are not looked at.

  kept = 0;

  i = 0;

  while (i < number_of_next_paths) {
    states = (uint64_t*) *(next_states + i);

    same = 0;

    j = 0;

    while (j < kept) {
      others = (uint64_t*) *(next_states + j);

      same = 1;

      slot = 0;

      if (*(next_waited + i))
        if (*(next_waited + j)) {
          // both waited: they are what they were when they were not joined
          same = 0;

          slot = number_of_slots;
        }

      while (slot < number_of_slots) {
        if (*(others + slot) != *(states + slot)) {
          if (is_bitvector(get_sid(line_of_nid(*(slot_nids + slot)))))
            same = 0;
          else if (*(arr_iw + *(states + slot)) <= JOIN_INDEX_BITS)
            same = same_known_elements(*(others + slot), *(states + slot));

          if (same == 0)
            slot = number_of_slots;
        }

        slot = slot + 1;
      }

      if (same) {
        guard = *(next_guards + j);

        *(next_cases + j) = (uint64_t) join_cases(guard, *(next_steps + j), (uint64_t*) *(next_cases + j),
          *(next_guards + i), *(next_steps + i), (uint64_t*) *(next_cases + i));
        *(next_steps + j) = joined_steps;

        *(next_waited + j) = 0;

        slot = 0;

        while (slot < number_of_slots) {
          if (*(others + slot) != *(states + slot))
            *(others + slot) = arr_ite(guard, *(others + slot), *(states + slot));

          slot = slot + 1;
        }

        *(next_guards + j) = aig_or(guard, *(next_guards + i));

        joined_paths = joined_paths + 1;

        j = kept;
      } else
        j = j + 1;
    }

    if (same == 0) {
      *(next_guards + kept) = *(next_guards + i);
      *(next_states + kept) = (uint64_t) states;
      *(next_steps + kept)  = *(next_steps + i);
      *(next_cases + kept)  = *(next_cases + i);

      *(next_waited + kept) = *(next_waited + i);

      *(next_histories + kept) = *(next_histories + i);

      kept = kept + 1;
    }

    i = i + 1;
  }

  number_of_next_paths = kept;
}

uint64_t check_bads(uint64_t guard) {
  uint64_t i;
  uint64_t* line;
  uint64_t any;
  uint64_t b;
  uint64_t found;
  uint64_t searching;

  // looks for bad states in the current frame of a path, once without
  // enumerating; returns the number of witnesses found

  found = 0;

  searching = 1;

  while (searching) {
    any = AIG_FALSE;

    i = 0;

    while (i < number_of_property_lines) {
      line = (uint64_t*) *(property_lines + i);

      if (get_op(line) == OP_BAD) {
        b = sym_bit(get_arg1(line));

        *(bad_lits + get_nid(line)) = b;

        any = aig_or(any, b);
      }

      i = i + 1;
    }

    bad_any = any;

    if (counting_paths) {
      // how many worlds of the path are in a bad state now, and no question
      // which: the worlds of the paths are disjoint, and so are the worlds
      // of a path that reach a bad state in different frames, since the
      // path goes on without them
      count_add(path_found, count_formula(aig_and(guard, any), paths_bad));

      return aig_and(guard, any) != AIG_FALSE;
    }

    if (aig_solve(aig_and(aig_and(guard, blocked), any))) {
      i = 0;

      while (i < number_of_property_lines) {
        line = (uint64_t*) *(property_lines + i);

        if (get_op(line) == OP_BAD)
          if (aig_model(*(bad_lits + get_nid(line))))
            printf("%s: bad %s after %lu instructions\n", selfie_name, (char*) get_arg2(line), frame_instructions());

        i = i + 1;
      }

      // the witness is excluded from now on

      blocked = aig_and(blocked, aig_not(sym_block_model(0)));

      if (witness_file != (char*) 0)
        write_witness();

      witnesses = witnesses + 1;

      found = found + 1;

      if (stop_at_first)
        searching = 0;
      else if (blocked == AIG_FALSE)
        // no free state: the bad state is reached on every run
        searching = 0;
    } else
      searching = 0;
  }

  return found;
}

void path_successors(uint64_t guard, uint64_t* states) {
  uint64_t n;
  uint64_t* line;
  uint64_t* successor;
  uint64_t slot;
  uint64_t value;
  uint64_t changed;
  uint64_t forks;
  uint64_t i;
  uint64_t j;
  uint64_t f;
  uint64_t first;
  uint64_t last;

  // next states: one successor, or several where a bit-vector state forks

  successor = zmalloc(number_of_slots * sizeof(uint64_t));

  changed = 0;
  forks   = 0;
  last    = 0;

  n = 0;

  while (n < number_of_step_lines) {
    line = (uint64_t*) *(step_lines + n);

    slot = *(state_slots + get_nid(get_arg1(line)));

    read_first = number_of_reads;

    number_of_cases = 0;

    if (and(path_forks, is_bitvector(get_sid(line)))) {
      cases_constant = 1;
      cases_visited  = 0;

      sym_cases(get_arg2(line), AIG_TRUE);

      if (cases_constant == 0)
        // not a choice between constants as a whole: no case may be taken for all
        number_of_cases = 0;
    }

    if (number_of_cases > 1) {
      *(fork_slots + forks)  = slot;
      *(fork_firsts + forks) = last;
      *(fork_counts + forks) = number_of_cases;

      i = 0;

      while (i < number_of_cases) {
        *(fork_guards + last + i) = *(case_guards + i);
        *(fork_values + last + i) = *(case_values + i);

        i = i + 1;
      }

      last = last + number_of_cases;

      forks = forks + 1;

      changed = 1;
    } else {
      if (number_of_cases == 1)
        value = *case_values;
      else
        value = sym_eval(get_arg2(line));

      *(successor + slot) = value;

      if (value != *(states + slot))
        changed = 1;
      else if (logging_reads)
        // the state stays as it is: it was not read for its next value
        forget_reads(get_nid(get_arg1(line)));
    }

    n = n + 1;
  }

  read_first = 0;

  keep_states(successor, states);

  if (changed == 0)
    if (frame_steps == 0) {
      // a state without next that had one value in the first frame has any in
      // the second, where a bad state may be reached that was not in the first

      n = 0;

      while (n < number_of_slots) {
        if (*(open_slots + n))
          if (*(sym_free + *(slot_nids + n)) == 0)
            changed = 1;

        n = n + 1;
      }
    }

  if (forks > 0)
    if (control_known == 0) {
      control_known = 1;
      control_slot  = *fork_slots;
    }

  if (changed == 0) {
    // the machine halted on this path: its worlds reach no bad state anymore
    halted_paths = halted_paths + 1;

    if (keeping_ledger)
      count_formula(guard, paths_halted);
  } else if (forks == 0)
    add_next_path(guard, successor, frame_steps + 1, frame_cases);
  else {
    // one successor per combination of cases that is reachable

    first = number_of_next_paths;

    add_next_path(guard, successor, frame_steps + 1, frame_cases);

    f = 0;

    while (f < forks) {
      slot = *(fork_slots + f);

      last = number_of_next_paths;

      i = first;

      while (i < last) {
        j = 0;

        while (j < *(fork_counts + f)) {
          guard = aig_and(*(next_guards + i), *(fork_guards + *(fork_firsts + f) + j));

          if (j + 1 < *(fork_counts + f)) {
            // a copy for all cases but the last, which takes the original

            successor = zmalloc(number_of_slots * sizeof(uint64_t));

            memcopy(successor, (uint64_t*) *(next_states + i), number_of_slots * sizeof(uint64_t));

            *(successor + slot) = *(fork_values + *(fork_firsts + f) + j);

            if (aig_solve(aig_and(guard, blocked))) {
              add_next_path(guard, successor, frame_steps + 1, frame_cases);

              forked_paths = forked_paths + 1;
            }
          } else {
            successor = (uint64_t*) *(next_states + i);

            *(successor + slot) = *(fork_values + *(fork_firsts + f) + j);

            if (aig_solve(aig_and(guard, blocked)))
              *(next_guards + i) = guard;
            else
              *(next_guards + i) = AIG_FALSE;
          }

          j = j + 1;
        }

        i = i + 1;
      }

      f = f + 1;
    }

    // drop unreachable originals

    i = first;
    j = first;

    while (i < number_of_next_paths) {
      if (*(next_guards + i) != AIG_FALSE) {
        *(next_guards + j) = *(next_guards + i);
        *(next_states + j) = *(next_states + i);

        j = j + 1;
      }

      i = i + 1;
    }

    number_of_next_paths = j;
  }
}

uint64_t path_step(uint64_t guard, uint64_t* states, uint64_t steps, uint64_t* cases) {
  uint64_t* line;
  uint64_t unconstrained;
  uint64_t gates;
  uint64_t violated;
  uint64_t n;

  frame_steps = steps;
  frame_cases = cases;

  unconstrained = guard;

  // a path taking a step is a region looked at, and its work the gates built for it
  measure_regions = measure_regions + 1;

  gates = aig_ands;

  // one step of a path: its frame, its constraints, its bad states, and its
  // successors; returns the number of witnesses found in the frame

  // the frame of this path

  frame_states(states, steps);

  sym_frame = sym_frame + 1;

  // constraints

  n = 0;

  while (n < number_of_property_lines) {
    line = (uint64_t*) *(property_lines + n);

    if (get_op(line) == OP_CONSTRAINT) {
      if (cut_step == CUT_AGAIN)
        check_kept(line, guard);
      else if (cut_step != CUT_ANY) {
        // where the state is any state the lemmas are supposed, not checked
        if (cut_step > 0) {
          if (cut_origin > 0)
            // the path comes from a state that the lemmas allow at another cut
            check_kept(line, guard);
          else {
            violated = violated_lemmas;

            check_lemma(line, guard);

            if (violated_lemmas > violated)
              cut_base_at = cut_value;
          }
        } else if (checking_lemmas)
          check_lemma(line, guard);
      }

      guard = aig_and(guard, sym_bit(get_arg1(line)));
    }

    n = n + 1;
  }

  if (cut_step == CUT_AGAIN) {
    // by induction the path is at an end here
    measure_work = measure_work + aig_ands - gates;

    return 0;
  }

  if (cut_step == CUT_CHECK) {
    // only the lemmas were to be checked
    measure_work = measure_work + aig_ands - gates;

    return 0;
  }

  if (keeping_ledger)
    if (guard != unconstrained)
      // the worlds of the path that violate a constraint are no worlds of it anymore
      count_formula(aig_and(unconstrained, aig_not(guard)), paths_constrained);

  // bad states

  n = 0;

  if (guard != AIG_FALSE)
    n = check_bads(guard);

  if (counting_paths) {
    if (n > 0) {
      // the path goes on with the worlds that are in no bad state

      guard = aig_and(guard, aig_not(bad_any));

      if (not(aig_solve(guard)))
        guard = AIG_FALSE;
    }
  } else if (n > 0) {
    if (cut_origin > 0) {
      cut_possible = 1;

      cut_from = *(cuts_value + cut_origin - 1);

      printf("%s: this bad state is reached from a state that the lemmas allow at %s = %lu, maybe by no run:\n", selfie_name, cut_name, cut_from);

      print_supposed();

      // it is no witness, and the path is at an end
      measure_work = measure_work + aig_ands - gates;

      return 0;
    }

    if (stop_at_first)
      return n;

    // is there input left on this path?

    if (not(aig_solve(aig_and(guard, blocked))))
      guard = AIG_FALSE;
  }

  if (guard != AIG_FALSE)
    path_successors(guard, states);

  measure_work = measure_work + aig_ands - gates;

  return n;
}

void any_start() {
  uint64_t slot;
  uint64_t* line;

  // a state of which nothing is known: every bit of it is open, whatever the
  // initial state is, and it need not be one that a run reaches

  good_guard  = AIG_TRUE;
  good_states = zmalloc(number_of_slots * sizeof(uint64_t));

  slot = 0;

  while (slot < number_of_slots) {
    line = line_of_nid(*(slot_nids + slot));

    if (is_bitvector(get_sid(line)))
      *(good_states + slot) = (uint64_t) bv_fresh(width_of(line));
    else
      *(good_states + slot) = arr_base(line, 1);

    slot = slot + 1;
  }
}

uint64_t any_step(uint64_t steps) {
  uint64_t* line;
  uint64_t* successor;
  uint64_t gates;
  uint64_t any;
  uint64_t found;
  uint64_t n;

  // the state after so many good steps from any state: returns 1 if it is bad
  // in no world, and else takes a step in the worlds in which it is good; a
  // question that takes more than is left of the work for them is given up

  measure_regions = measure_regions + 1;

  gates = aig_ands;

  frame_states(good_states, steps);

  sym_frame = sym_frame + 1;

  any = AIG_FALSE;

  n = 0;

  while (n < number_of_property_lines) {
    line = (uint64_t*) *(property_lines + n);

    if (get_op(line) == OP_CONSTRAINT)
      good_guard = aig_and(good_guard, sym_bit(get_arg1(line)));
    else if (get_op(line) == OP_BAD)
      any = aig_or(any, sym_bit(get_arg1(line)));

    n = n + 1;
  }

  if (steps > 0) {
    question_limit   = PROVE_WORK - proving_work;
    question_gave_up = 0;

    found = aig_solve(aig_and(good_guard, any));

    question_limit = 0;

    if (question_gave_up) {
      measure_work = measure_work + aig_ands - gates;

      return 0;
    }

    if (found == 0) {
      measure_work = measure_work + aig_ands - gates;

      return 1;
    }
  }

  good_guard = aig_and(good_guard, aig_not(any));

  successor = zmalloc(number_of_slots * sizeof(uint64_t));

  n = 0;

  while (n < number_of_step_lines) {
    line = (uint64_t*) *(step_lines + n);

    *(successor + *(state_slots + get_nid(get_arg1(line)))) = sym_eval(get_arg2(line));

    n = n + 1;
  }

  keep_states(successor, good_states);

  good_states = successor;

  measure_work = measure_work + aig_ands - gates;

  return 0;
}

uint64_t prove_step(uint64_t steps) {
  uint64_t work;
  uint64_t proven;

  // the corollary of induction over steps, see bitr.md: the paths have reached
  // no bad state after fewer than so many steps; if from any state, reachable
  // or not, none is reached after so many good steps either, none ever is

  work = measure_work;

  if (steps == 1) {
    any_start();

    any_step(0);
  }

  proven = any_step(steps);

  proving_work = proving_work + measure_work - work;

  if (question_gave_up)
    // no further question: the bounded check goes on alone
    proving_work = PROVE_WORK;

  if (proven)
    proven_steps = steps;
  else if (proving_work >= PROVE_WORK)
    printf("%s: no proof: the question from any state is given up at %lu steps, the bounded check goes on alone\n", selfie_name, steps);

  return proven;
}

// -----------------------------------------------------------------
// ---------------------------- FRAMES -----------------------------
// -----------------------------------------------------------------

// lemmas by the number of steps, the corollary of that name in bitr.md: per
// level i a set of states, given by lemmas, that every state after at most i
// steps is in, that has no bad state, and from which a step leads into the
// set of level i + 1. If two sets that follow each other are the same, no bad
// state is ever reached. Known as IC3 and as property-directed reachability.
//
// A cube is a table of its size and its elements, twice a bit of the state
// plus the value of the bit: the states whose bits have these values. A lemma
// excludes a cube, up to a level, and is in the sets of all levels up to it.
//
// All questions are about one state and one step from it, so there is one
// formula for all of them. A question is a list of facts, literals that are
// true on the trail before the loop begins; which of them the answer no needed
// is found by going back from the clause that was violated

uint64_t frames_variable() {
  uint64_t capacity;

  // a variable that is not a gate: one per level, true if the lemmas of the
  // level hold, and one for the clause that holds for the question at hand

  capacity = variable_capacity;

  carry_vars = carry_vars + 1;

  carry_extend(carry_vars);

  if (variable_capacity > capacity) {
    question_marks  = grow_words(question_marks, capacity, variable_capacity);
    reach_marks     = grow_words(reach_marks, capacity, variable_capacity);
    reach_variables = grow_words(reach_variables, capacity, variable_capacity);
  }

  *(carry_order + carry_vars - 1) = carry_vars - 1;

  heap_insert(carry_vars - 1);

  return carry_vars - 1;
}

void frames_level() {
  uint64_t capacity;

  // one more level

  frames_levels = frames_levels + 1;

  if (frames_levels >= frames_capacity) {
    capacity = 2 * frames_capacity + 64;

    frames_literals    = grow_words(frames_literals, frames_capacity, capacity);
    frames_obligations = grow_words(frames_obligations, frames_capacity, capacity);

    frames_capacity = capacity;
  }

  *(frames_literals + frames_levels) = 2 * frames_variable();
}

uint64_t frames_apply() {
  uint64_t i;
  uint64_t* line;

  // lemmas are about the bits of the state after any number of steps

  i = 0;

  while (i < number_of_slots) {
    line = line_of_nid(*(slot_nids + i));

    if (is_bitvector(get_sid(line)) == 0)
      return 0;

    if (*(open_slots + i))
      if (*(sym_free + get_nid(line)) == 0)
        // an input with a value in the first step
        return 0;

    i = i + 1;
  }

  return 1;
}

void frames_properties() {
  uint64_t* line;
  uint64_t n;

  // the bad states and the constraints, in any state

  frames_constraints = smalloc(number_of_property_lines * sizeof(uint64_t));

  number_of_frames_constraints = 0;

  frames_bad = AIG_FALSE;

  n = 0;

  while (n < number_of_property_lines) {
    line = (uint64_t*) *(property_lines + n);

    if (get_op(line) == OP_CONSTRAINT) {
      *(frames_constraints + number_of_frames_constraints) = sym_bit(get_arg1(line));

      number_of_frames_constraints = number_of_frames_constraints + 1;
    } else if (get_op(line) == OP_BAD)
      frames_bad = aig_or(frames_bad, sym_bit(get_arg1(line)));

    n = n + 1;
  }

  frames_bad = aig_known(frames_bad);
}

void frames_word(uint64_t* line, uint64_t* initial) {
  uint64_t* state;
  uint64_t* word;
  uint64_t* next;
  uint64_t slot;
  uint64_t i;

  // the bits of a state: each is an input, its next value a literal over
  // these inputs, and its initial value 0, 1, or, if it is open, 2

  state = get_arg1(line);

  slot = *(state_slots + get_nid(state));

  next = (uint64_t*) sym_eval(get_arg2(line));
  word = (uint64_t*) *(good_states + slot);

  i = 0;

  while (i < width_of(state)) {
    *(bit_literals + number_of_state_bits) = bv_lit(word, i);
    *(bit_nexts + number_of_state_bits)    = aig_known(bv_lit(next, i));

    if (*(sym_free + get_nid(state)))
      *(bit_initials + number_of_state_bits) = 2;
    else
      *(bit_initials + number_of_state_bits) = bv_lit((uint64_t*) *(initial + slot), i) % 2;

    *(bit_nids + number_of_state_bits)   = get_nid(state);
    *(bit_places + number_of_state_bits) = i;

    number_of_state_bits = number_of_state_bits + 1;

    i = i + 1;
  }
}

uint64_t kind_of(uint64_t nid) {
  // the word that stands for all of the same kind

  while (*(kinds + nid) != nid) {
    *(kinds + nid) = *(kinds + *(kinds + nid));

    nid = *(kinds + nid);
  }

  return nid;
}

void same_kind(uint64_t* a, uint64_t* b) {
  // the model brings two words together; not by a constant, which goes with
  // words of any kind

  if (is_bitvector(get_sid(a)))
    if (is_bitvector(get_sid(b)))
      if (width_of(a) == width_of(b))
        if (not(is_constant_op(get_op(a))))
          if (not(is_constant_op(get_op(b))))
            *(kinds + kind_of(get_nid(a))) = kind_of(get_nid(b));
}

void find_kinds() {
  uint64_t nid;
  uint64_t* line;
  char* op;

  // two words are of the same kind if one is given to the other, compared
  // with it, or added to it, or if there is a choice between them, and if both
  // are of the same kind as a third

  kinds = smalloc((max_nid + 1) * sizeof(uint64_t));

  nid = 0;

  while (nid <= max_nid) {
    *(kinds + nid) = nid;

    nid = nid + 1;
  }

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != (uint64_t*) 0) {
      op = get_op(line);

      if (or(or(op == OP_INIT, op == OP_NEXT), is_comparison_operator(op)))
        same_kind(get_arg1(line), get_arg2(line));
      else if (op == OP_ITE) {
        same_kind(line, get_arg2(line));
        same_kind(line, get_arg3(line));
      } else if (or(op == OP_ADD, op == OP_SUB)) {
        same_kind(line, get_arg1(line));
        same_kind(line, get_arg2(line));
      }
    }

    nid = nid + 1;
  }

  measure_work = measure_work + max_nid;
}

void add_candidate(uint64_t literal, uint64_t nid, uint64_t place) {
  *(candidate_literals + number_of_candidates) = aig_known(literal);
  *(candidate_nids + number_of_candidates)     = nid;
  *(candidate_places + number_of_candidates)   = place;

  number_of_candidates = number_of_candidates + 1;
}

void find_comparisons() {
  uint64_t nid;
  uint64_t* line;

  // of words in the model, those that bad states, constraints, and next
  // values are made of

  nid = 1;

  while (nid <= max_nid) {
    if (*(sym_stamps + nid) == sym_frame) {
      line = line_of_nid(nid);

      if (is_comparison_operator(get_op(line)))
        if (is_bitvector(get_sid(get_arg1(line))))
          if (width_of(get_arg1(line)) > 1)
            add_candidate(bv_lit((uint64_t*) *(sym_values + nid), 0), nid, 0);
    }

    nid = nid + 1;
  }
}

void find_pairs() {
  uint64_t limit;
  uint64_t i;
  uint64_t j;
  uint64_t* a;
  uint64_t* b;

  // two words of the state of the same kind may be equal, whether or not the
  // model ever compares them

  limit = number_of_candidates + number_of_state_bits;

  i = 0;

  while (i < number_of_step_lines) {
    a = get_arg1((uint64_t*) *(step_lines + i));

    if (width_of(a) > 1) {
      j = 0;

      while (j < i) {
        b = get_arg1((uint64_t*) *(step_lines + j));

        measure_work = measure_work + 1;

        if (kind_of(get_nid(a)) == kind_of(get_nid(b)))
          if (number_of_candidates < limit)
            add_candidate(bv_eq((uint64_t*) *(good_states + *(state_slots + get_nid(a))),
              (uint64_t*) *(good_states + *(state_slots + get_nid(b)))), get_nid(a), get_nid(b));

        j = j + 1;
      }
    }

    i = i + 1;
  }
}

void mark_gates() {
  uint64_t n;

  // all that is below a marked gate; the children of a gate come before it

  n = condition_nodes;

  while (n > 1) {
    n = n - 1;

    if (*(gate_marks + n))
      if (not(aig_is_input(n))) {
        *(gate_marks + *(aig_left + n) / 2)  = 1;
        *(gate_marks + *(aig_right + n) / 2) = 1;
      }
  }

  measure_work = measure_work + condition_nodes;
}

uint64_t literal_after(uint64_t literal) {
  uint64_t next;

  // after a step; a constant is one for the blaster

  next = *(gate_nexts + literal / 2) - 1;

  if (next <= AIG_TRUE)
    if (aig_zero != 0)
      next = aig_zero + next;

  if (literal % 2)
    return aig_not(next);
  else
    return next;
}

uint64_t of_literal(uint64_t value, uint64_t literal) {
  // the value of a literal by that of its node, 2 is not known

  if (value == 2)
    return 2;
  else
    return (value + literal % 2) % 2;
}

uint64_t of_both(uint64_t a, uint64_t b) {
  // the value of a conjunction by those of its children, 2 is not known

  if (or(a == 0, b == 0))
    return 0;
  else if (and(a == 1, b == 1))
    return 1;
  else
    return 2;
}

void find_state_gates() {
  uint64_t n;
  uint64_t a;
  uint64_t b;

  // the gates below comparisons that depend on the state only, their values
  // after a step, by putting the next values of the bits in, and initially

  *gate_nexts = 1;

  if (aig_zero != 0)
    *(gate_nexts + aig_zero / 2) = aig_zero + 1;

  n = 0;

  while (n < number_of_state_bits) {
    *(gate_nexts + *(bit_literals + n) / 2)    = *(bit_nexts + n) + 1;
    *(gate_initials + *(bit_literals + n) / 2) = *(bit_initials + n);

    n = n + 1;
  }

  n = 1;

  while (n < condition_nodes) {
    if (*(gate_marks + n))
      if (not(aig_is_input(n))) {
        a = *(aig_left + n);
        b = *(aig_right + n);

        if (*(gate_nexts + a / 2) != 0)
          if (*(gate_nexts + b / 2) != 0) {
            // one after the other, see aig_or_ands
            a = literal_after(a);
            b = literal_after(b);

            *(gate_nexts + n) = aig_and(a, b) + 1;

            a = *(aig_left + n);
            b = *(aig_right + n);

            *(gate_initials + n) = of_both(of_literal(*(gate_initials + a / 2), a), of_literal(*(gate_initials + b / 2), b));
          }
      }

    n = n + 1;
  }
}

void add_condition(uint64_t candidate) {
  uint64_t literal;

  literal = *(candidate_literals + candidate);

  *(bit_literals + number_of_elements) = literal;
  *(bit_nexts + number_of_elements)    = aig_known(literal_after(literal));
  *(bit_initials + number_of_elements) = of_literal(*(gate_initials + literal / 2), literal);
  *(bit_nids + number_of_elements)     = *(candidate_nids + candidate);
  *(bit_places + number_of_elements)   = *(candidate_places + candidate);

  number_of_elements = number_of_elements + 1;
}

void find_conditions() {
  uint64_t size;
  uint64_t i;
  uint64_t n;

  // the comparisons that depend on the state only, and are not a constant or a
  // bit of the state

  size = max_nid + number_of_state_bits + 1;

  candidate_literals = smalloc(size * sizeof(uint64_t));
  candidate_nids     = smalloc(size * sizeof(uint64_t));
  candidate_places   = smalloc(size * sizeof(uint64_t));

  number_of_candidates = 0;

  find_kinds();
  find_comparisons();
  find_pairs();

  condition_nodes = aig_nodes;

  gate_marks    = zmalloc(condition_nodes * sizeof(uint64_t));
  gate_nexts    = zmalloc(condition_nodes * sizeof(uint64_t));
  gate_initials = zmalloc(condition_nodes * sizeof(uint64_t));
  gate_elements = zmalloc(condition_nodes * sizeof(uint64_t));

  i = 0;

  while (i < number_of_candidates) {
    *(gate_marks + *(candidate_literals + i) / 2) = 1;

    i = i + 1;
  }

  mark_gates();

  find_state_gates();

  i = 0;

  while (i < number_of_candidates) {
    n = *(candidate_literals + i) / 2;

    if (n > 0)
      if (not(aig_is_input(n)))
        if (*(gate_nexts + n) != 0)
          if (*(gate_elements + n) == 0)
            if (number_of_elements < 2 * number_of_state_bits) {
              *(gate_elements + n) = 1;

              add_condition(i);
            }

    i = i + 1;
  }
}

void find_input_words() {
  uint64_t nid;
  uint64_t* line;
  uint64_t is_open;

  // the words that are open again in every step, as far as the step reads them

  input_words = zmalloc((max_nid + 1) * sizeof(uint64_t));

  nid = 1;

  while (nid <= max_nid) {
    if (*(sym_stamps + nid) == sym_frame) {
      line = line_of_nid(nid);

      if (get_op(line) == OP_STATE)
        is_open = *(open_slots + *(state_slots + nid));
      else
        is_open = get_op(line) == OP_INPUT;

      if (is_open)
        *(input_words + nid) = *(sym_values + nid);
    }

    nid = nid + 1;
  }
}

void frames_model() {
  uint64_t* initial;
  uint64_t bits;
  uint64_t n;

  // one step from any state

  initial = first_states;

  any_start();

  frame_states(good_states, 0);

  sym_frame = sym_frame + 1;

  frames_properties();

  bits = 0;

  n = 0;

  while (n < number_of_step_lines) {
    bits = bits + width_of(get_arg1((uint64_t*) *(step_lines + n)));

    n = n + 1;
  }

  if (frames_compares)
    // as many conditions as bits, at most
    n = 2 * bits;
  else
    n = bits;

  bit_literals = smalloc((n + 1) * sizeof(uint64_t));
  bit_nexts    = smalloc((n + 1) * sizeof(uint64_t));
  bit_initials = smalloc((n + 1) * sizeof(uint64_t));
  bit_nids     = smalloc((n + 1) * sizeof(uint64_t));
  bit_places   = smalloc((n + 1) * sizeof(uint64_t));
  bit_reached  = zmalloc((n + 1) * sizeof(uint64_t));

  number_of_state_bits = 0;

  n = 0;

  while (n < number_of_step_lines) {
    frames_word((uint64_t*) *(step_lines + n), initial);

    n = n + 1;
  }

  number_of_elements = number_of_state_bits;

  find_input_words();

  if (frames_compares)
    find_conditions();

  node_bits = zmalloc(aig_nodes * sizeof(uint64_t));

  n = 0;

  while (n < number_of_elements) {
    *(node_bits + *(bit_literals + n) / 2) = n + 1;

    n = n + 1;
  }
}

void add_fan(uint64_t child, uint64_t gate) {
  *(fan_gates + *(gate_elements + child)) = gate;

  *(gate_elements + child) = *(gate_elements + child) + 1;
}

void find_fans() {
  uint64_t n;
  uint64_t a;
  uint64_t b;

  // per node below a condition the gates that it is a child of

  mark_gates();

  fan_firsts = zmalloc((condition_nodes + 1) * sizeof(uint64_t));
  fan_gates  = smalloc((2 * condition_nodes + 1) * sizeof(uint64_t));

  n = 1;

  while (n < condition_nodes) {
    if (*(gate_marks + n))
      if (not(aig_is_input(n))) {
        a = *(aig_left + n) / 2 + 1;
        b = *(aig_right + n) / 2 + 1;

        *(fan_firsts + a) = *(fan_firsts + a) + 1;
        *(fan_firsts + b) = *(fan_firsts + b) + 1;
      }

    n = n + 1;
  }

  n = 0;

  while (n < condition_nodes) {
    // where the next one goes
    *(gate_elements + n) = *(fan_firsts + n);

    *(fan_firsts + n + 1) = *(fan_firsts + n + 1) + *(fan_firsts + n);

    n = n + 1;
  }

  n = 1;

  while (n < condition_nodes) {
    if (*(gate_marks + n))
      if (not(aig_is_input(n))) {
        add_fan(*(aig_left + n) / 2, n);
        add_fan(*(aig_right + n) / 2, n);
      }

    n = n + 1;
  }
}

void reach_conditions() {
  uint64_t i;
  uint64_t n;

  // the conditions all of whose bits are reached; with these their next values
  // depend on no bits that are not

  i = 0;

  while (i < number_of_state_bits) {
    if (*(bit_reached + i) == 0)
      *(gate_nexts + *(bit_literals + i) / 2) = 0;

    i = i + 1;
  }

  n = 1;

  while (n < condition_nodes) {
    if (*(gate_marks + n))
      if (not(aig_is_input(n)))
        if (or(*(gate_nexts + *(aig_left + n) / 2) == 0, *(gate_nexts + *(aig_right + n) / 2) == 0))
          *(gate_nexts + n) = 0;

    // for find_fans
    *(gate_marks + n) = 0;

    n = n + 1;
  }

  i = number_of_state_bits;

  while (i < number_of_elements) {
    n = *(bit_literals + i) / 2;

    if (*(gate_nexts + n) != 0) {
      *(bit_reached + i) = 1;
      *(gate_marks + n)  = 1;

      cnf_add(*(bit_literals + i));
      cnf_add(*(bit_nexts + i));
    }

    i = i + 1;
  }

  find_fans();

  known_stamps = zmalloc(condition_nodes * sizeof(uint64_t));
  known_values = smalloc(condition_nodes * sizeof(uint64_t));
  known_nodes  = smalloc(condition_nodes * sizeof(uint64_t));

  found_conditions = smalloc((number_of_elements + 1) * sizeof(uint64_t));
}

void frames_cone() {
  uint64_t i;
  uint64_t n;

  // the gates and the bits that bad states and constraints depend on, after
  // any number of steps

  cnf_build(frames_bad);

  i = 0;

  while (i < number_of_frames_constraints) {
    cnf_add(*(frames_constraints + i));

    i = i + 1;
  }

  i = 0;

  while (i < cone_size) {
    n = *(node_bits + *(cone_nodes + i));

    if (n > 0) {
      *(bit_reached + n - 1) = 1;

      cnf_add(*(bit_nexts + n - 1));
    }

    i = i + 1;
  }

  if (number_of_elements > number_of_state_bits)
    reach_conditions();
}

void frames_formula() {
  uint64_t root;

  // the formula of the run without a question

  carry_started = 0;

  frames_cone();

  root = 2 * *cone_nodes;

  carry_solver(root);

  // the units of the question about the root are taken out again

  number_of_all_clauses = carry_question;

  number_of_clauses = number_of_all_clauses;

  // from now on what was learned is kept, see solve

  carry_new      = 0;
  carry_question = 0;

  question_marks = zmalloc(variable_capacity * sizeof(uint64_t));

  reach_marks     = zmalloc(variable_capacity * sizeof(uint64_t));
  reach_variables = zmalloc(variable_capacity * sizeof(uint64_t));

  question_clause = smalloc((number_of_elements + 2) * sizeof(uint64_t));

  number_of_facts = 0;

  element_stamps = zmalloc((2 * number_of_elements + 2) * sizeof(uint64_t));
  node_stamps    = zmalloc(aig_nodes * sizeof(uint64_t));

  // a node reached the first time puts its two children on the stack
  node_stack = smalloc((2 * aig_nodes + number_of_elements + number_of_frames_constraints + 2) * sizeof(uint64_t));

  found_bits   = smalloc((number_of_elements + 1) * sizeof(uint64_t));
  found_inputs = smalloc(aig_nodes * sizeof(uint64_t));
  smaller_cube = smalloc((number_of_elements + 2) * sizeof(uint64_t));
  needed_cube  = smalloc((number_of_elements + 2) * sizeof(uint64_t));

  asked_cube   = smalloc((number_of_elements + 2) * sizeof(uint64_t));

  question_literal = 2 * frames_variable();

  reach_stamps = zmalloc(aig_nodes * sizeof(uint64_t));
  reach_nodes  = smalloc(aig_nodes * sizeof(uint64_t));

  lemma_bits   = smalloc((number_of_elements + 1) * sizeof(uint64_t));
  bit_is_lemma = zmalloc((number_of_elements + 1) * sizeof(uint64_t));

  number_of_lemma_bits = 0;
}

void reach(uint64_t literal) {
  // the question at hand depends on the literal of the graph

  literal = literal / 2;

  if (literal > 0)
    if (*(reach_stamps + literal) != reach_mark) {
      *(reach_stamps + literal) = reach_mark;

      *(reach_nodes + reach_top) = literal;

      reach_top = reach_top + 1;
    }
}

void begin_reach() {
  uint64_t i;

  // what every question depends on: the constraints, and the bits in lemmas

  reach_mark = reach_mark + 1;

  reach_top = 0;

  i = 0;

  while (i < number_of_frames_constraints) {
    reach(*(frames_constraints + i));

    i = i + 1;
  }

  i = 0;

  while (i < number_of_lemma_bits) {
    reach(*(bit_literals + *(lemma_bits + i)));

    i = i + 1;
  }
}

void end_reach() {
  uint64_t i;
  uint64_t n;

  // and all gates below, of which those with a variable are for the loop; the
  // two conjunctions inside a choice have none

  reach_size = 0;

  i = 0;

  while (i < reach_top) {
    n = *(reach_nodes + i);

    if (*(carry_var + n) != 0) {
      *(reach_variables + reach_size) = *(carry_var + n) - 1;

      *(reach_marks + *(carry_var + n) - 1) = reach_mark;

      reach_size = reach_size + 1;
    }

    if (not(aig_is_input(n))) {
      reach(*(aig_left + n));
      reach(*(aig_right + n));
    }

    i = i + 1;
  }

  measure_work = measure_work + reach_top;

  // the loop makes its heap of them
  heap_clear();

  heap_made = 0;
}

void mark_clause(uint64_t clause) {
  uint64_t i;

  i = *(clause_starts + clause);

  while (i < *(clause_starts + clause + 1)) {
    *(question_marks + literal_variable(*(clause_literals + i))) = question_mark;

    i = i + 1;
  }
}

void explain_question() {
  uint64_t t;
  uint64_t variable;

  // the facts that the answer no needed, and what follows from them on the
  // way: from the variables marked so far back over the trail, on which
  // nothing is supposed, every literal implied marks the clause that did it

  t = trail_size;

  while (t > 0) {
    t = t - 1;

    variable = literal_variable(*(trail + t));

    if (*(question_marks + variable) == question_mark)
      if (*(variable_reasons + variable) > 0)
        mark_clause(*(variable_reasons + variable) - 1);
  }

  question_explained = 1;
}

void explain_conflict(uint64_t clause) {
  // the clause is violated with nothing supposed

  question_mark = question_mark + 1;

  mark_clause(clause);

  explain_question();
}

uint64_t is_fact_needed(uint64_t literal) {
  if (question_explained)
    return *(question_marks + literal_variable(literal)) == question_mark;
  else
    // it is not known which are
    return 1;
}

void add_fact(uint64_t literal) {
  uint64_t capacity;

  if (number_of_facts == fact_capacity) {
    capacity = 2 * fact_capacity + 64;

    question_facts = grow_words(question_facts, fact_capacity, capacity);

    fact_capacity = capacity;
  }

  *(question_facts + number_of_facts) = literal;

  number_of_facts = number_of_facts + 1;
}

uint64_t state_fact(uint64_t literal, uint64_t value) {
  // the literal of the loop that says that a literal of the graph has the value

  literal = carry_literal(literal);

  if (value)
    return literal;
  else
    return negation(literal);
}

uint64_t suppose_fact(uint64_t literal) {
  // returns 0 if the facts before say that it is false

  if (literal_value(literal) == VALUE_OPEN)
    assign_literal(literal);
  else if (literal_value(literal) == VALUE_FALSE) {
    question_mark = question_mark + 1;

    *(question_marks + literal_variable(literal)) = question_mark;

    explain_question();

    return 0;
  }

  return 1;
}

uint64_t suppose_facts() {
  uint64_t i;

  // the units learned, true in every question, the input that stands for
  // false, the constraints, and the facts of this question

  i = 0;

  while (i < carry_unit_count) {
    if (suppose_fact(*(carry_units + i)) == 0)
      return 0;

    i = i + 1;
  }

  if (aig_zero != 0)
    if (*(carry_var + aig_zero / 2) != 0)
      if (suppose_fact(carry_literal(aig_zero + 1)) == 0)
        return 0;

  i = 0;

  while (i < number_of_frames_constraints) {
    if (*(frames_constraints + i) == AIG_FALSE) {
      // no state satisfies the constraints: no fact is needed
      question_mark = question_mark + 1;

      question_explained = 1;

      return 0;
    } else if (*(frames_constraints + i) != AIG_TRUE)
      if (suppose_fact(carry_literal(*(frames_constraints + i))) == 0)
        return 0;

    i = i + 1;
  }

  i = 0;

  while (i < number_of_facts) {
    if (suppose_fact(*(question_facts + i)) == 0)
      return 0;

    i = i + 1;
  }

  return 1;
}

void skip_examined_clauses() {
  // the clauses added since that the next question need not examine: a
  // question may be answered before all of them were

  while (carry_new < number_of_all_clauses) {
    if (*(clause_attached + carry_new) == 0)
      if (*(clause_deleted + carry_new) == 0)
        if (*(clause_starts + carry_new + 1) - *(clause_starts + carry_new) > 1)
          return;

    carry_new = carry_new + 1;
  }
}

uint64_t ask_facts() {
  uint64_t answer;

  // is there a world in which all facts are true? if so it is in model_values.
  // When the budget is used up the answer is that there may be one, which
  // proves nothing, and there is no world to look at: see frames_gave_up

  if (frames_unbound == 0)
    if (measure_work - frames_work >= frames_budget)
      frames_gave_up = 1;

  if (frames_gave_up) {
    number_of_facts = 0;

    return 1;
  }

  sat_calls = sat_calls + 1;

  measure_work = measure_work + number_of_facts;

  question_explained = 0;

  answer = 0;

  if (suppose_facts()) {
    asking_whether = 1;

    if (and(estimate_reaches, and(estimate_branches, bracket_watches))) {
      // the heap has the variables, and a watched clause may be left open
      end_reach();

      reaching = 1;
    }

    asking_facts = 1;

    if (frames_unbound == 0)
      question_limit = frames_budget - (measure_work - frames_work);

    answer = solve();

    question_limit = 0;

    asking_facts = 0;

    if (reaching) {
      reaching = 0;

      // the next question has a heap of its own
      heap_clear();

      heap_made = 0;
    }

    if (question_gave_up) {
      frames_gave_up = 1;

      answer = 1;
    }

    carry_question = 1;

    if (bracket_watches)
      skip_examined_clauses();

    sat_total_variables = sat_total_variables + number_of_variables;
    sat_total_conflicts = sat_total_conflicts + empty_regions;
    sat_total_decisions = sat_total_decisions + undecided_regions;

    measure_regions = measure_regions + brackets_taken;
    measure_work    = measure_work + clauses_visited + heap_steps;

    heap_steps = 0;

    if (number_of_variables > sat_max_variables)
      sat_max_variables = number_of_variables;

    // the formula as it is, with what was learned
    if (*(clause_starts + number_of_all_clauses) + number_of_all_clauses > measure_clauses)
      measure_clauses = *(clause_starts + number_of_all_clauses) + number_of_all_clauses;
  }

  unassign_to(0);

  number_of_facts = 0;

  return answer;
}

uint64_t has_literal(uint64_t clause, uint64_t literal) {
  uint64_t i;

  i = *(clause_starts + clause);

  while (i < *(clause_starts + clause + 1)) {
    if (*(clause_literals + i) == literal)
      return 1;

    i = i + 1;
  }

  return 0;
}

void end_question(uint64_t clause) {
  uint64_t first;

  // the clauses from this one on that hold for the question at hand only are
  // forgotten: its own, and those learned from it, which all have the literal
  // it depends on, since a clause learned keeps what is false by a fact

  first = clause;

  while (clause < number_of_all_clauses) {
    if (*(clause_deleted + clause) == 0)
      if (has_literal(clause, negation(question_literal))) {
        *(clause_deleted + clause) = 1;

        if (*(clause_glues + clause) > 0) {
          // it was learned
          remembered_clauses = remembered_clauses - 1;

          remembered_words = remembered_words - (*(clause_starts + clause + 1) - *(clause_starts + clause) + 1);
        }
      }

    clause = clause + 1;
  }

  // the last clauses are taken out: a watch list may still have their numbers,
  // and drops a clause that does not watch its literal

  while (number_of_all_clauses > first) {
    if (*(clause_deleted + number_of_all_clauses - 1) == 0)
      first = number_of_all_clauses;
    else
      number_of_all_clauses = number_of_all_clauses - 1;
  }

  if (carry_new > number_of_all_clauses)
    carry_new = number_of_all_clauses;
}

uint64_t node_value(uint64_t literal) {
  uint64_t n;
  uint64_t value;

  // in the world found; a conjunction inside a choice has no variable

  n = literal / 2;

  if (n == 0)
    return literal % 2;

  if (*(carry_var + n) != 0)
    value = *(model_values + *(carry_var + n) - 1) == VALUE_TRUE;
  else if (aig_is_input(n))
    value = 0;
  else
    value = node_value(*(aig_left + n)) * node_value(*(aig_right + n));

  return (value + literal % 2) % 2;
}

uint64_t push_children(uint64_t top, uint64_t n) {
  uint64_t a;
  uint64_t b;

  // a conjunction is true by both children, and false by one that is false,
  // if possible one that was looked at already

  a = *(aig_left + n);
  b = *(aig_right + n);

  if (node_value(2 * n)) {
    *(node_stack + top)     = a / 2;
    *(node_stack + top + 1) = b / 2;

    return top + 2;
  } else if (node_value(a))
    a = b;
  else if (node_value(b) == 0)
    if (*(node_stamps + b / 2) == frames_stamp)
      a = b;

  *(node_stack + top) = a / 2;

  return top + 1;
}

void know_node(uint64_t n, uint64_t value) {
  *(known_stamps + n) = known_stamp;
  *(known_values + n) = value;

  *(known_nodes + known_top) = n;

  known_top = known_top + 1;
}

uint64_t known_literal(uint64_t literal) {
  // 0 or 1 if the cube at hand implies it, and 2 if not

  if (*(known_stamps + literal / 2) == known_stamp)
    return of_literal(*(known_values + literal / 2), literal);
  else
    return 2;
}

uint64_t imply_conditions(uint64_t size) {
  uint64_t conditions;
  uint64_t value;
  uint64_t gate;
  uint64_t i;
  uint64_t j;
  uint64_t n;

  // the conditions that have the same value in all states that have the bits
  // found, whatever their other bits: they take no state out of the cube;
  // returns how many there are

  known_stamp = known_stamp + 1;

  known_top = 0;

  if (aig_zero != 0)
    know_node(aig_zero / 2, 0);

  i = 0;

  while (i < size) {
    n = *(bit_literals + *(found_bits + i)) / 2;

    know_node(n, node_value(2 * n));

    i = i + 1;
  }

  conditions = 0;

  i = 0;

  while (i < known_top) {
    n = *(known_nodes + i);

    if (*(node_bits + n) > number_of_state_bits) {
      *(found_conditions + conditions) = *(node_bits + n) - 1;

      conditions = conditions + 1;
    }

    j = *(fan_firsts + n);

    while (j < *(fan_firsts + n + 1)) {
      gate = *(fan_gates + j);

      measure_work = measure_work + 1;

      if (*(known_stamps + gate) != known_stamp) {
        value = of_both(known_literal(*(aig_left + gate)), known_literal(*(aig_right + gate)));

        if (value != 2)
          know_node(gate, value);
      }

      j = j + 1;
    }

    i = i + 1;
  }

  return conditions;
}

uint64_t* explain_state(uint64_t* target) {
  uint64_t top;
  uint64_t size;
  uint64_t conditions;
  uint64_t n;
  uint64_t i;
  uint64_t* cube;

  // the bits of the state found by which, with the inputs found, a step leads
  // into the target, or, without one, the state is bad, and by which it
  // satisfies the constraints: every state that has them does the same; before
  // them the conditions that they imply. The inputs are in found_inputs

  frames_stamp = frames_stamp + 1;

  top = 0;

  if (target == (uint64_t*) 0) {
    *node_stack = frames_bad / 2;

    top = 1;
  } else {
    i = 1;

    while (i <= *target) {
      // the bits of the target imply its conditions
      if (*(target + i) / 2 < number_of_state_bits) {
        *(node_stack + top) = *(bit_nexts + *(target + i) / 2) / 2;

        top = top + 1;
      }

      i = i + 1;
    }
  }

  i = 0;

  while (i < number_of_frames_constraints) {
    *(node_stack + top) = *(frames_constraints + i) / 2;

    top = top + 1;

    i = i + 1;
  }

  size = 0;

  number_of_found_inputs = 0;

  while (top > 0) {
    top = top - 1;

    n = *(node_stack + top);

    measure_work = measure_work + 1;

    if (*(node_stamps + n) != frames_stamp) {
      *(node_stamps + n) = frames_stamp;

      if (n > 0) {
        if (not(aig_is_input(n)))
          top = push_children(top, n);
        else if (*(node_bits + n) > 0) {
          *(found_bits + size) = *(node_bits + n) - 1;

          size = size + 1;
        } else {
          *(found_inputs + number_of_found_inputs) = 2 * n + 1 - node_value(2 * n);

          number_of_found_inputs = number_of_found_inputs + 1;
        }
      }
    }
  }

  conditions = 0;

  if (number_of_elements > number_of_state_bits)
    conditions = imply_conditions(size);

  cube = smalloc((conditions + size + 1) * sizeof(uint64_t));

  *cube = conditions + size;

  i = 0;

  while (i < conditions) {
    n = *(found_conditions + i);

    *(cube + i + 1) = 2 * n + known_literal(*(bit_literals + n));

    i = i + 1;
  }

  i = 0;

  while (i < size) {
    n = *(found_bits + i);

    *(cube + conditions + i + 1) = 2 * n + node_value(*(bit_literals + n));

    i = i + 1;
  }

  return cube;
}

uint64_t* new_way(uint64_t* rest) {
  uint64_t* way;
  uint64_t i;

  // a way to a bad state from every state of the cube explained last: how many
  // steps it has before the state that is bad, the inputs of the first one,
  // and the rest of it, from the cube that this step leads into

  way = smalloc((number_of_found_inputs + 3) * sizeof(uint64_t));

  *way = (uint64_t) rest;

  if (rest == (uint64_t*) 0)
    *(way + 1) = 0;
  else
    *(way + 1) = *(rest + 1) + 1;

  *(way + 2) = number_of_found_inputs;

  i = 0;

  while (i < number_of_found_inputs) {
    *(way + 3 + i) = *(found_inputs + i);

    i = i + 1;
  }

  return way;
}

uint64_t is_not_initial(uint64_t element) {
  // no initial state has this value of the bit

  if (*(bit_initials + element / 2) == 2)
    return 0;
  else
    return *(bit_initials + element / 2) != element % 2;
}

uint64_t has_initial_state(uint64_t* cube) {
  uint64_t i;

  i = 1;

  while (i <= *cube) {
    if (is_not_initial(*(cube + i)))
      return 0;

    i = i + 1;
  }

  return 1;
}

void add_level_facts(uint64_t level) {
  uint64_t i;

  // the state is in the set of the level: the lemmas of the level and of all
  // levels above it hold; at level 0 it is an initial state

  if (level == 0) {
    i = 0;

    while (i < number_of_state_bits) {
      if (*(bit_reached + i))
        if (*(bit_initials + i) != 2)
          add_fact(state_fact(*(bit_literals + i), *(bit_initials + i)));

      i = i + 1;
    }

    level = 1;
  }

  while (level <= frames_levels) {
    add_fact(*(frames_literals + level));

    level = level + 1;
  }
}

void add_cube_clause(uint64_t literal, uint64_t* cube) {
  uint64_t i;
  uint64_t element;

  // if the literal is true, the state is not in the cube

  *question_clause = negation(literal);

  i = 1;

  while (i <= *cube) {
    element = *(cube + i);

    *(question_clause + i) = negation(state_fact(*(bit_literals + element / 2), element % 2));

    i = i + 1;
  }

  add_clause(question_clause, *cube + 1);
}

uint64_t impossible_element(uint64_t* cube) {
  uint64_t i;
  uint64_t next;

  // an element that no state has after a step, whatever the state before,
  // since the next value of the bit is a constant, or 0

  i = 1;

  while (i <= *cube) {
    next = *(bit_nexts + *(cube + i) / 2);

    if (next <= AIG_TRUE)
      if (next != *(cube + i) % 2)
        return i;

    i = i + 1;
  }

  return 0;
}

uint64_t is_element_needed(uint64_t element) {
  uint64_t next;

  next = *(bit_nexts + element / 2);

  if (next <= AIG_TRUE)
    return 0;
  else
    return is_fact_needed(carry_literal(next));
}

void needed_elements(uint64_t* cube, uint64_t impossible) {
  uint64_t i;
  uint64_t size;
  uint64_t outside;
  uint64_t needed;

  // the elements by which no step leads into the cube, and one more, if they
  // are not enough to exclude every initial state

  size    = 0;
  outside = 0; // 1 if no initial state has the elements

  i = 1;

  while (i <= *cube) {
    if (impossible > 0)
      needed = (i == impossible);
    else
      needed = is_element_needed(*(cube + i));

    if (needed) {
      size = size + 1;

      *(needed_cube + size) = *(cube + i);

      if (is_not_initial(*(cube + i)))
        outside = 1;
    }

    i = i + 1;
  }

  i = 1;

  while (outside == 0) {
    // the cube has no initial state
    if (is_not_initial(*(cube + i))) {
      size = size + 1;

      *(needed_cube + size) = *(cube + i);

      outside = 1;
    }

    i = i + 1;
  }

  *needed_cube = size;
}

uint64_t is_reached_from(uint64_t level, uint64_t* cube) {
  uint64_t clause;
  uint64_t impossible;
  uint64_t element;
  uint64_t reached;
  uint64_t i;

  // does a step lead into the cube, which has no initial state, from a state
  // of the level that is not in the cube itself? If not, needed_cube is a cube
  // of which the same is true, with as many of the elements as were needed

  reached = 0;

  impossible = impossible_element(cube);

  if (impossible == 0) {
    clause = number_of_all_clauses;

    add_cube_clause(question_literal, cube);

    add_fact(question_literal);

    add_level_facts(level);

    begin_reach();

    i = 1;

    while (i <= *cube) {
      element = *(cube + i);

      reach(*(bit_literals + element / 2));
      reach(*(bit_nexts + element / 2));

      if (*(bit_nexts + element / 2) > AIG_TRUE)
        add_fact(state_fact(*(bit_nexts + element / 2), element % 2));

      i = i + 1;
    }

    reached = ask_facts();

    end_question(clause);
  }

  if (reached == 0)
    needed_elements(cube, impossible);

  return reached;
}

void stamp_cube(uint64_t* cube) {
  uint64_t i;

  frames_stamp = frames_stamp + 1;

  i = 1;

  while (i <= *cube) {
    *(element_stamps + *(cube + i)) = frames_stamp;

    i = i + 1;
  }
}

uint64_t stamped_elements(uint64_t* cube) {
  uint64_t i;
  uint64_t n;

  // how many elements of the cube are in the cube that was stamped last

  measure_work = measure_work + 1;

  n = 0;

  i = 1;

  while (i <= *cube) {
    if (*(element_stamps + *(cube + i)) == frames_stamp)
      n = n + 1;

    i = i + 1;
  }

  return n;
}

void add_lemma_clause(uint64_t lemma) {
  *(lemma_clauses + lemma) = number_of_all_clauses;

  add_cube_clause(*(frames_literals + *(lemma_levels + lemma)), (uint64_t*) *(lemma_cubes + lemma));
}

void forget_lemmas(uint64_t* cube, uint64_t level) {
  uint64_t from;
  uint64_t to;

  // a lemma up to this level or less that excludes only states of the cube
  // says nothing that excluding the cube does not say

  stamp_cube(cube);

  to = 0;

  from = 0;

  while (from < frames_lemmas) {
    if (*(lemma_levels + from) <= level)
      if (stamped_elements((uint64_t*) *(lemma_cubes + from)) == *cube) {
        *(clause_deleted + *(lemma_clauses + from)) = 1;

        *(lemma_levels + from) = 0;
      }

    if (*(lemma_levels + from) > 0) {
      *(lemma_cubes + to)   = *(lemma_cubes + from);
      *(lemma_levels + to)  = *(lemma_levels + from);
      *(lemma_clauses + to) = *(lemma_clauses + from);

      to = to + 1;
    }

    from = from + 1;
  }

  frames_lemmas = to;
}

void reach_lemma(uint64_t* cube) {
  uint64_t i;

  // the elements of the cube are in a lemma

  i = 1;

  while (i <= *cube) {
    if (*(bit_is_lemma + *(cube + i) / 2) == 0) {
      *(bit_is_lemma + *(cube + i) / 2) = 1;

      *(lemma_bits + number_of_lemma_bits) = *(cube + i) / 2;

      number_of_lemma_bits = number_of_lemma_bits + 1;
    }

    i = i + 1;
  }
}

void add_lemma(uint64_t* cube, uint64_t level) {
  uint64_t capacity;
  uint64_t* lemma;

  // no state after at most so many steps is in the cube

  forget_lemmas(cube, level);

  reach_lemma(cube);

  if (frames_lemmas == lemma_capacity) {
    capacity = 2 * lemma_capacity + 1024;

    lemma_cubes   = grow_words(lemma_cubes, lemma_capacity, capacity);
    lemma_levels  = grow_words(lemma_levels, lemma_capacity, capacity);
    lemma_clauses = grow_words(lemma_clauses, lemma_capacity, capacity);

    lemma_capacity = capacity;
  }

  lemma = smalloc((*cube + 1) * sizeof(uint64_t));

  memcopy(lemma, cube, (*cube + 1) * sizeof(uint64_t));

  *(lemma_cubes + frames_lemmas)  = (uint64_t) lemma;
  *(lemma_levels + frames_lemmas) = level;

  add_lemma_clause(frames_lemmas);

  frames_lemmas = frames_lemmas + 1;

  lemma_words = lemma_words + *cube + 1;
}

uint64_t is_excluded(uint64_t* cube, uint64_t level) {
  uint64_t i;
  uint64_t* lemma;

  // by one lemma of the level or a level above

  stamp_cube(cube);

  i = 0;

  while (i < frames_lemmas) {
    lemma = (uint64_t*) *(lemma_cubes + i);

    if (*(lemma_levels + i) >= level)
      if (*lemma <= *cube)
        if (stamped_elements(lemma) == *lemma)
          return 1;

    i = i + 1;
  }

  return 0;
}

void copy_without(uint64_t* cube, uint64_t element) {
  uint64_t from;
  uint64_t to;

  to = 0;

  from = 1;

  while (from <= *cube) {
    if (from != element) {
      to = to + 1;

      *(smaller_cube + to) = *(cube + from);
    }

    from = from + 1;
  }

  *smaller_cube = to;
}

uint64_t keep_needed(uint64_t* cube, uint64_t tried) {
  uint64_t size;
  uint64_t i;
  uint64_t next;

  // the cube becomes the needed one, with the elements that were tried and
  // cannot be left out first; returns the first element that was not tried

  frames_stamp = frames_stamp + 1;

  i = 1;

  while (i < tried) {
    *(element_stamps + *(cube + i)) = frames_stamp;

    i = i + 1;
  }

  size = *needed_cube;

  next = 1;

  i = 1;

  while (i <= size) {
    if (*(element_stamps + *(needed_cube + i)) == frames_stamp) {
      *(cube + next) = *(needed_cube + i);

      next = next + 1;
    }

    i = i + 1;
  }

  tried = next;

  i = 1;

  while (i <= size) {
    if (*(element_stamps + *(needed_cube + i)) != frames_stamp) {
      *(cube + next) = *(needed_cube + i);

      next = next + 1;
    }

    i = i + 1;
  }

  *cube = size;

  return tried;
}

void generalize(uint64_t* cube, uint64_t level) {
  uint64_t i;

  // no step leads into the cube from the level: leaves out one element after
  // the other as long as that is true of what is left, so that it has more states

  i = 1;

  while (i <= *cube) {
    copy_without(cube, i);

    if (has_initial_state(smaller_cube))
      i = i + 1;
    else if (is_reached_from(level, smaller_cube))
      i = i + 1;
    else
      i = keep_needed(cube, i);
  }
}

void oblige(uint64_t* cube, uint64_t level, uint64_t* way) {
  uint64_t* obligation;

  // the cube, from which this way leads to a bad state, is to be excluded up
  // to the level

  if (free_obligations != (uint64_t*) 0) {
    obligation = free_obligations;

    free_obligations = (uint64_t*) *obligation;
  } else
    obligation = smalloc(3 * sizeof(uint64_t));

  *obligation       = *(frames_obligations + level);
  *(obligation + 1) = (uint64_t) cube;
  *(obligation + 2) = (uint64_t) way;

  *(frames_obligations + level) = (uint64_t) obligation;
}

void ask_about(uint64_t* cube, uint64_t conditions) {
  uint64_t size;
  uint64_t bit;
  uint64_t asked;
  uint64_t i;

  // asked_cube becomes the conditions of the cube with its states of one bit,
  // or its bits

  size = 0;

  i = 1;

  while (i <= *cube) {
    bit = *(cube + i) / 2;

    asked = bit < number_of_state_bits;

    if (conditions) {
      if (asked)
        asked = width_of(line_of_nid(*(bit_nids + bit))) == 1;
      else
        asked = 1;
    }

    if (asked) {
      size = size + 1;

      *(asked_cube + size) = *(cube + i);
    }

    i = i + 1;
  }

  *asked_cube = size;
}

uint64_t is_excluded_by_conditions(uint64_t* cube, uint64_t level) {
  // is there no step from the level into the states that have the conditions
  // of the cube? They are more than those of the cube, and a lemma about words
  // is often one where there are many about bits

  if (*(cube + 1) / 2 < number_of_state_bits)
    // it has none
    return 0;

  ask_about(cube, 1);

  if (*asked_cube == *cube)
    return 0;

  if (has_initial_state(asked_cube))
    return 0;

  return is_reached_from(level, asked_cube) == 0;
}

uint64_t is_cube_reached(uint64_t* cube, uint64_t level) {
  // does a step lead from the level into the cube? If not, needed_cube is a
  // cube of which the same is true

  if (number_of_elements == number_of_state_bits)
    return is_reached_from(level, cube);

  if (is_excluded_by_conditions(cube, level))
    return 0;

  // the bits alone are the same cube; if a condition says that no initial
  // state is in it, a bit does, since the initial values of bits, as far as
  // they are known, would imply another value of the condition

  ask_about(cube, 0);

  return is_reached_from(level, asked_cube);
}

uint64_t copy_elements(uint64_t* to, uint64_t size, uint64_t* from, uint64_t conditions) {
  uint64_t i;

  // the conditions or the bits, after those that are there

  i = 1;

  while (i <= *from) {
    if ((*(from + i) / 2 >= number_of_state_bits) == conditions) {
      size = size + 1;

      *(to + size) = *(from + i);
    }

    i = i + 1;
  }

  return size;
}

uint64_t exclude_cube(uint64_t* cube, uint64_t level, uint64_t* way) {
  uint64_t* before;
  uint64_t* lemma;

  // excludes the cube up to the level, or obliges to exclude first the states
  // from which a step leads into it; returns 0 if one of them is initial, or
  // if the budget is used up

  if (is_excluded(cube, level)) {
    if (level < frames_levels)
      oblige(cube, level + 1, way);

    return 1;
  }

  if (is_cube_reached(cube, level - 1)) {
    if (frames_gave_up)
      return 0;

    before = explain_state(cube);

    if (or(level == 1, has_initial_state(before))) {
      first_cube = before;
      first_way  = new_way(way);

      return 0;
    }

    oblige(cube, level, way);
    oblige(before, level - 1, new_way(way));

    return 1;
  }

  lemma = smalloc((*needed_cube + 1) * sizeof(uint64_t));

  // the bits first, so that they are left out before the conditions

  *lemma = copy_elements(lemma, copy_elements(lemma, 0, needed_cube, 0), needed_cube, 1);

  generalize(lemma, level - 1);

  // up to the last level for which it is true

  while (level < frames_levels) {
    if (is_reached_from(level, lemma)) {
      add_lemma(lemma, level);

      oblige(cube, level + 1, way);

      return 1;
    }

    level = level + 1;
  }

  add_lemma(lemma, level);

  return 1;
}

uint64_t meet_obligations() {
  uint64_t level;
  uint64_t* obligation;

  // the lowest level first; returns 0 if a run from an initial state to a bad
  // state was found, or if the budget is used up

  level = 1;

  while (level <= frames_levels) {
    obligation = (uint64_t*) *(frames_obligations + level);

    if (obligation == (uint64_t*) 0)
      level = level + 1;
    else {
      *(frames_obligations + level) = *obligation;

      *obligation = (uint64_t) free_obligations;

      free_obligations = obligation;

      if (exclude_cube((uint64_t*) *(obligation + 1), level, (uint64_t*) *(obligation + 2)) == 0)
        return 0;

      if (level > 1)
        level = level - 1;
    }
  }

  return 1;
}

uint64_t is_bad_in(uint64_t level) {
  // is a state of the level bad?

  add_level_facts(level);

  begin_reach();

  reach(frames_bad);

  if (frames_bad != AIG_TRUE)
    add_fact(carry_literal(frames_bad));

  return ask_facts();
}

uint64_t raise_lemmas(uint64_t level) {
  uint64_t i;
  uint64_t left;

  // the lemmas of the level that are true after one more step are lemmas of
  // the level above; returns how many are not

  left = 0;

  i = 0;

  while (i < frames_lemmas) {
    if (*(lemma_levels + i) == level) {
      if (is_reached_from(level, (uint64_t*) *(lemma_cubes + i)))
        left = left + 1;
      else {
        *(clause_deleted + *(lemma_clauses + i)) = 1;

        *(lemma_levels + i) = level + 1;

        add_lemma_clause(i);
      }
    }

    i = i + 1;
  }

  return left;
}

uint64_t is_closed() {
  uint64_t level;

  // is the set of a level that of the level above? then it is proven_level

  level = 1;

  while (level < frames_levels) {
    if (raise_lemmas(level) == 0) {
      proven_level = level;

      return 1;
    }

    level = level + 1;
  }

  return 0;
}

uint64_t write_cube(uint64_t fd, uint64_t nid, uint64_t sid, uint64_t* cube) {
  uint64_t i;
  uint64_t bit;
  uint64_t value;

  // lines from nid on, the last of which is that the state is not in the
  // cube: one of the elements has the other value

  i = 1;

  while (i <= *cube) {
    bit = *(cube + i) / 2;

    value = nid;

    if (bit < number_of_state_bits)
      dprintf(fd, "%lu slice %lu %lu %lu %lu\n", nid, sid, *(bit_nids + bit), *(bit_places + bit), *(bit_places + bit));
    else if (*(bit_places + bit) != 0)
      dprintf(fd, "%lu eq %lu %lu %lu\n", nid, sid, *(bit_nids + bit), *(bit_places + bit));
    else
      // a line of the model
      value = *(bit_nids + bit);

    if (value == nid)
      nid = nid + 1;

    if (*(cube + i) % 2) {
      dprintf(fd, "%lu not %lu %lu\n", nid, sid, value);

      value = nid;

      nid = nid + 1;
    }

    if (i > 1) {
      dprintf(fd, "%lu or %lu %lu %lu\n", nid, sid, value, cube_nid);

      value = nid;

      nid = nid + 1;
    }

    cube_nid = value;

    i = i + 1;
  }

  return nid;
}

uint64_t write_proof() {
  uint64_t fd;
  uint64_t nid;
  uint64_t sid;
  uint64_t all;
  uint64_t i;
  uint64_t n;

  // the lemmas of the proof, as lines that may follow those of the model: the
  // last line is a comment with the nid of the line that says that all are
  // true; returns how many there are

  fd = 0;

  sid = max_nid + 1;
  all = max_nid + 2;
  nid = max_nid + 3;

  if (proof_name != (char*) 0) {
    fd = open_write_only(proof_name, S_IRUSR_IWUSR_IRGRP_IROTH);

    if (signed_less_than(fd, 0)) {
      printf("%s: could not create %s\n", selfie_name, proof_name);

      exit(EXITCODE_IOERROR);
    }

    dprintf(fd, "%lu sort bitvec 1\n", sid);
    dprintf(fd, "%lu one %lu\n", all, sid);
  }

  n = 0;

  i = 0;

  while (i < frames_lemmas) {
    if (*(lemma_levels + i) > proven_level) {
      n = n + 1;

      if (proof_name != (char*) 0) {
        nid = write_cube(fd, nid, sid, (uint64_t*) *(lemma_cubes + i));

        dprintf(fd, "%lu and %lu %lu %lu\n", nid, sid, cube_nid, all);

        all = nid;

        nid = nid + 1;
      }
    }

    i = i + 1;
  }

  if (proof_name != (char*) 0)
    dprintf(fd, "; %lu lemmas: %lu\n", n, all);

  return n;
}

void end_frames() {
  // the bounded check begins with a formula of its own

  carry_started    = 0;
  carry_var_gates  = 0;
  carry_vars       = 0;
  carry_question   = 0;
  carry_learned    = 0;
  carry_unit_count = 0;

  number_of_facts = 0;

  // and with tables of its own: those of a formula that grew are not all as
  // large as it is, the ledgers are not, see carry_extend
  variable_capacity = 0;
}

uint64_t frames_find() {
  uint64_t* cube;

  // looks for a level that closes the proof, up to the bound if there is one:
  // returns 1 if there is one, 0 if a bad state is reached, by first_way from
  // first_cube, 2 at the bound, and 3 if the budget is used up. At the bound it may
  // be called again without one, and goes on where it is, and after
  // resume_frames as well

  if (frames_levels == 0)
    if (is_bad_in(0)) {
      if (frames_gave_up)
        return 3;

      first_cube = explain_state((uint64_t*) 0);
      first_way  = new_way((uint64_t*) 0);

      return 0;
    }

  while (or(frames_resumed, or(frames_unbound, frames_levels + 1 < max_steps))) {
    if (frames_resumed)
      frames_resumed = 0;
    else {
      frames_level();

      if (frames_levels > 1)
        if (is_closed())
          return 1;
    }

    while (is_bad_in(frames_levels)) {
      if (frames_gave_up)
        return 3;

      cube = explain_state((uint64_t*) 0);

      oblige(cube, frames_levels, new_way((uint64_t*) 0));

      if (meet_obligations() == 0) {
        if (frames_gave_up)
          return 3;

        return 0;
      }
    }
  }

  return 2;
}

void resume_frames() {
  uint64_t i;

  // frames goes on where it was given up. The formula and what the loop
  // learned are the run's and were the bounded check's meanwhile, so the
  // formula is made anew, from the same gates, with a variable per level and
  // a clause per lemma. The obligations are cubes and are still there; the one
  // at hand is found again

  end_frames();

  // what is built is not about the steps of a run up to the bound
  run_steps_left = 0;

  frames_gave_up = 0;

  frames_formula();

  i = 1;

  while (i <= frames_levels) {
    *(frames_literals + i) = 2 * frames_variable();

    i = i + 1;
  }

  i = 0;

  while (i < frames_lemmas) {
    reach_lemma((uint64_t*) *(lemma_cubes + i));

    add_lemma_clause(i);

    i = i + 1;
  }

  frames_resumed = frames_levels > 0;

  frames_work = measure_work;
}

uint64_t suppose_inputs(uint64_t* way, uint64_t* marks, uint64_t guard) {
  uint64_t nid;
  uint64_t* word;
  uint64_t* value;
  uint64_t literal;
  uint64_t mark;
  uint64_t i;

  // the worlds of the guard in which the inputs of the step at hand are those
  // of the first step of the way

  i = 0;

  while (i < *(way + 2)) {
    literal = *(way + 3 + i);

    *(marks + literal / 2) = literal % 2 + 1;

    i = i + 1;
  }

  nid = 1;

  while (nid <= max_nid) {
    word = (uint64_t*) *(input_words + nid);

    if (word != (uint64_t*) 0) {
      value = (uint64_t*) sym_eval(line_of_nid(nid));

      i = 0;

      while (i < width_of(line_of_nid(nid))) {
        mark = *(marks + bv_lit(word, i) / 2);

        if (mark == 1)
          guard = aig_and(guard, bv_lit(value, i));
        else if (mark == 2)
          guard = aig_and(guard, aig_not(bv_lit(value, i)));

        i = i + 1;
      }
    }

    nid = nid + 1;
  }

  // the next step has marks of its own

  i = 0;

  while (i < *(way + 2)) {
    *(marks + *(way + 3 + i) / 2) = 0;

    i = i + 1;
  }

  return guard;
}

uint64_t suppose_first_cube() {
  uint64_t guard;
  uint64_t literal;
  uint64_t bit;
  uint64_t i;

  // the worlds whose initial state is in the first cube: those of its bits
  // that the model leaves open have the values that they have there

  guard = AIG_TRUE;

  i = 1;

  while (i <= *first_cube) {
    bit = *(first_cube + i) / 2;

    if (bit < number_of_state_bits)
      if (*(bit_initials + bit) == 2) {
        literal = bv_lit((uint64_t*) *(first_states + *(state_slots + *(bit_nids + bit))), *(bit_places + bit));

        if (*(first_cube + i) % 2 == 0)
          literal = aig_not(literal);

        guard = aig_and(guard, literal);
      }

    i = i + 1;
  }

  return guard;
}

void go_first_way() {
  uint64_t* marks;
  uint64_t* way;
  uint64_t* states;
  uint64_t* successor;
  uint64_t* line;
  uint64_t guard;
  uint64_t gates;
  uint64_t steps;
  uint64_t n;

  // the way that frames found is a run: it is gone from the initial state with
  // the inputs that it has, which is evaluation, and prints its witness. That
  // it ends in a bad state is a check of frames

  gates = aig_ands;

  marks = zmalloc(aig_nodes * sizeof(uint64_t));

  blocked = AIG_TRUE;

  frame_cases = (uint64_t*) 0;

  guard  = suppose_first_cube();
  states = first_states;
  way    = first_way;
  steps  = 0;

  while (way != (uint64_t*) 0) {
    measure_regions = measure_regions + 1;

    frame_steps = steps;

    frame_states(states, steps);

    sym_frame = sym_frame + 1;

    guard = suppose_inputs(way, marks, guard);

    n = 0;

    while (n < number_of_property_lines) {
      line = (uint64_t*) *(property_lines + n);

      if (get_op(line) == OP_CONSTRAINT)
        guard = aig_and(guard, sym_bit(get_arg1(line)));

      n = n + 1;
    }

    way = (uint64_t*) *way;

    if (way != (uint64_t*) 0) {
      successor = zmalloc(number_of_slots * sizeof(uint64_t));

      n = 0;

      while (n < number_of_step_lines) {
        line = (uint64_t*) *(step_lines + n);

        *(successor + *(state_slots + get_nid(get_arg1(line)))) = sym_eval(get_arg2(line));

        n = n + 1;
      }

      keep_states(successor, states);

      states = successor;

      steps = steps + 1;
    }
  }

  measure_work = measure_work + aig_ands - gates;

  if (check_bads(guard) == 0) {
    printf("%s: the run that frames found does not reach a bad state\n", selfie_name);

    exit(EXITCODE_SYSTEMERROR);
  }
}

uint64_t conclude_frames(uint64_t found) {
  uint64_t lemmas;
  uint64_t steps;

  // what frames_find found, at the end of a turn: returns 1 if the run is at
  // an end, and 0 if the bounded check is to go on

  if (found == 2)
    if (path_again) {
      printf("%s: bound of %lu instructions reached with %lu lemmas, frames goes on\n", selfie_name, max_steps, frames_lemmas);

      frames_unbound = 1;

      found = frames_find();
    }

  frames_waiting = 0;

  if (found == 1) {
    lemmas = write_proof();

    printf("%s: no bad state is reached after any number of instructions, by %lu lemmas that every step keeps\n", selfie_name, lemmas);
  } else if (found == 2)
    printf("%s: bound of %lu instructions reached with %lu lemmas\n", selfie_name, max_steps, frames_lemmas);
  else if (found == 3) {
    if (path_again) {
      frames_waiting = 1;

      printf("%s: no proof yet: the turn of frames is over at %lu instructions with %lu lemmas\n", selfie_name, frames_levels, frames_lemmas);
    } else
      printf("%s: no proof: frames is given up at %lu instructions with %lu lemmas, the bounded check goes on alone\n", selfie_name, frames_levels, frames_lemmas);

    // the bounded check decides
    found = 0;
  } else {
    steps = *(first_way + 1) + 1;

    if (frames_unbound)
      // the bounded check has a bound, and no bad state up to it
      printf("%s: a bad state is reached after %lu instructions, says frames, beyond the bound of %lu\n", selfie_name, steps, max_steps);
    else
      printf("%s: a bad state is reached after %lu instructions, says frames\n", selfie_name, steps);

    end_frames();

    if (stop_at_first) {
      go_first_way();

      return 1;
    }

    // all witnesses are asked for: the bounded check goes that far
    max_steps = steps;

    return frames_unbound;
  }

  end_frames();

  return found > 0;
}

uint64_t prove_frames() {
  uint64_t decided;

  // returns 1 if the run is at an end, and 0 if the bounded check is to go on

  if (frames_apply() == 0) {
    printf("%s: frames is for models without arrays and without inputs that have an initial value,\n", selfie_name);
    printf("%s: the bounded check goes on alone\n", selfie_name);

    return 0;
  }

  frames_model();

  if (frames_bad == AIG_FALSE) {
    printf("%s: no bad state is reached after any number of instructions: no state is bad\n", selfie_name);

    write_proof();

    return 1;
  }

  if (or(frames_bad == AIG_TRUE, max_steps == 0))
    // nothing to prove
    return 0;

  frames_formula();

  frames_budget = FRAMES_WORK;
  frames_work   = measure_work;

  decided = conclude_frames(frames_find());

  // the next turn, if there are any
  bounded_budget = 2 * frames_budget;
  bounded_work   = measure_work;

  return decided;
}

void frames_turn() {
  uint64_t steps_left;

  // the turn of the bounded check is over: every turn has twice the work of
  // the one before, whoever has it, so neither question waits for ever for
  // the other, and what is done again is a part of what was done

  steps_left = run_steps_left;

  frames_budget = 2 * bounded_budget;

  resume_frames();

  frames_decided = conclude_frames(frames_find());

  run_steps_left = steps_left;

  run_again();

  bounded_budget = 2 * frames_budget;
  bounded_work   = measure_work;
}

void prove_again() {
  // the bounded check is at its bound and found no bad state, so nothing waits
  // for frames any more, and its turn has no end

  frames_unbound = 1;

  printf("%s: frames goes on without a bound\n", selfie_name);

  resume_frames();

  conclude_frames(frames_find());
}

// -----------------------------------------------------------------
// ----------------------------- PATHS -----------------------------
// -----------------------------------------------------------------

uint64_t bmc() {
  uint64_t p;
  uint64_t found;
  uint64_t n;
  uint64_t round;
  uint64_t waits;
  uint64_t guard;
  uint64_t* swap;

  // the loop on a model, see bitr.md: a frontier of paths, each a region of
  // worlds given by a guard, with the state that each of its worlds is in.
  // A model has a direction, which a formula has not: the next state is a
  // function of the state, so a step of a path is evaluation and neither
  // splits nor empties it. In a round,
  //
  //   the estimate says which paths take a step: all, or with wait not
  //   the ones with a path behind them that may still arrive;
  //
  //   the bracket of a path that takes a step enters in the ledger of
  //   paths the worlds that reached the bound as open, the worlds that
  //   violate a constraint, the worlds in a bad state as bad, by asking
  //   the loop on the formula of the guard, and the path as halted if
  //   its state does not change; else it evaluates the step;
  //
  //   the estimate splits the path where the next value of a bit-vector
  //   state is a choice between constants, such as the program counter
  //   after a branch on input, so that control is known on every path
  //   and only data is open, which is what makes the bracket evaluation;
  //
  //   the bracket joins paths that it sees to be one but for data.
  //
  // The guards of the paths and the regions of the ledger are a partition
  // of all worlds at all times. Returns the number of witnesses found.

  printf("%s: ********************************************************************************\n", selfie_name);

  sym_init(0);

  link_nids();

  // the next, constraint, and bad lines, listed once for all steps
  collect_lines();

  if (counting_paths)
    // the ledger says which worlds halt, which is about all states
    path_cones = 0;
  else if (or(cut_name != (char*) 0, loops_name != (char*) 0))
    // and these say which words are written
    path_cones = 0;

  find_step_lines();

  init_paths();

  first_states = (uint64_t*) *path_states;

  if (path_frames)
    if (prove_frames())
      return 0;

  if (cut_name != (char*) 0) {
    if (find_state(cut_name) == UNUSED) {
      printf("%s: no state %s to cut at\n", selfie_name, cut_name);

      exit(EXITCODE_BADARGUMENTS);
    }

    cut_slot = *(state_slots + get_nid(find_state(cut_name)));
  }

  if (loops_name != (char*) 0) {
    if (find_state(loops_name) == UNUSED) {
      printf("%s: no state %s to say loops by\n", selfie_name, loops_name);

      exit(EXITCODE_BADARGUMENTS);
    }

    if (cut_name != (char*) 0) {
      printf("%s: -loops says where a cut may be, and is not used with -cut\n", selfie_name);

      exit(EXITCODE_BADARGUMENTS);
    }

    loops_slot = *(state_slots + get_nid(find_state(loops_name)));

    // the state by which a path is somewhere is not one of the words written
    cut_slot = loops_slot;

    cut_slots   = zmalloc(CUT_WORDS * sizeof(uint64_t));
    cut_indices = zmalloc(CUT_WORDS * sizeof(uint64_t));

    loops_said  = zmalloc(LOOPS * sizeof(uint64_t));
    loops_twice = zmalloc(LOOPS * sizeof(uint64_t));

    read_log = zmalloc(2 * READ_LOG * sizeof(uint64_t));

    *path_histories = (uint64_t) new_history((uint64_t*) 0, (uint64_t*) *path_states, 0);
  }

  blocked = AIG_TRUE;

  found = 0;

  round = 0;

  while (number_of_paths > 0) {
    number_of_next_paths = 0;

    if (path_waits)
      if (control_known)
        set_controls();

    p = 0;

    while (p < number_of_paths) {
      waits = 0;

      if (path_waits)
        if (control_known)
          waits = path_waiting(p);

      if (waits) {
        frame_history = (uint64_t*) *(path_histories + p);

        waiting = 1;

        add_next_path(*(path_guards + p), (uint64_t*) *(path_states + p), *(path_steps + p), (uint64_t*) *(path_cases + p));

        waiting = 0;
      } else {
        cut_next_paths = number_of_next_paths;

        cut_arrival(p);

        if (loops_name != (char*) 0) {
          frame_history = (uint64_t*) *(path_histories + p);

          report_loop(p);
        }

        guard = path_before_bound(p);

        if (guard != AIG_FALSE) {
          if (loops_name != (char*) 0) {
            number_of_reads = 0;

            logging_reads = 1;
          }

          n = path_step(guard, (uint64_t*) *(path_states + p), *(path_steps + p), (uint64_t*) *(path_cases + p));

          cut_step = 0;

          if (logging_reads) {
            logging_reads = 0;

            keep_reads(cut_next_paths);
          }

          found = found + n;

          if (n > 0)
            if (counting_paths == 0)
              if (stop_at_first) {
                // not all worlds were looked at
                stopped_at_first = 1;

                return found;
              }
        }
      }

      if (frames_decided)
        return found;

      p = p + 1;
    }

    if (path_joins)
      join_paths();

    if (frames_decided)
      return found;

    round = round + 1;

    if (path_proves)
      if (found == 0)
        // a path at the bound was not looked at in this round
        if (bound_paths == 0)
          if (number_of_next_paths > 0)
            if (proving_work < PROVE_WORK)
              if (prove_step(round)) {
                printf("%s: no bad state is reached after any number of instructions: none in the first %lu,\n", selfie_name, round);
                printf("%s: and from any state none after %lu good ones\n", selfie_name, round);

                return found;
              }

    if (path_forks == 0)
      if (round < max_steps)
        run_step(max_steps - round + 1);

    if (verbose)
      printf("%s: %lu rounds: %lu paths, %lu and-nodes, %lu bit vectors, %lu array nodes, %lu reads, %lu SAT calls, %lu conflicts\n", selfie_name,
        round, number_of_next_paths, aig_ands, bv_count, arr_count - 1, memo_count, sat_calls, sat_total_conflicts);

    swap = path_guards;

    path_guards = next_guards;
    next_guards = swap;

    swap = path_states;

    path_states = next_states;
    next_states = swap;

    swap = path_steps;

    path_steps = next_steps;
    next_steps = swap;

    swap = path_cases;

    path_cases = next_cases;
    next_cases = swap;

    swap = path_histories;

    path_histories = next_histories;
    next_histories = swap;

    number_of_paths = number_of_next_paths;

    if (number_of_paths > max_paths)
      max_paths = number_of_paths;
  }

  if (bound_paths > 0) {
    printf("%s: bound of %lu instructions reached on %lu paths\n", selfie_name, max_steps, bound_paths);

    if (found == 0)
      if (frames_waiting)
        prove_again();
  } else if (number_of_step_lines < number_of_next_lines)
    printf("%s: halted after %lu instructions on all inputs that reach no bad state, but for states that none depends on\n", selfie_name, last_step + 1);
  else
    printf("%s: halted after %lu instructions on all inputs that reach no bad state\n", selfie_name, last_step + 1);

  if (counting_paths) {
    if (keeping_ledger)
      // the ledger first: if it does not account for all worlds, there is no count
      print_path_ledger();

    print_path_count();
  }

  return found;
}

uint64_t* declared_bits(uint64_t* state_nid, uint64_t index, uint64_t width) {
  uint64_t* r;
  uint64_t value;
  uint64_t bits;
  uint64_t i;

  // the bits of an open state, or of an element of one: all open, unless
  // the state is declared; then its lowest bits are open if they are
  // counted over, and the others are the bits of the value the element is
  // fixed to, or zero

  if (number_of_overs + number_of_fixed + number_of_zeros == 0)
    return bv_fresh(width);

  value = 0;

  i = 0;

  while (i < number_of_fixed) {
    if (*(fixed_states + i) == (uint64_t) state_nid)
      if (*(fixed_indices + i) == index)
        value = *(fixed_values + i);

    i = i + 1;
  }

  bits = 0;

  i = 0;

  while (i < number_of_overs) {
    if (*(over_states + i) == (uint64_t) state_nid)
      if (*(over_indices + i) == index)
        bits = *(over_bits + i);

    i = i + 1;
  }

  // the bits of the value, as a constant has them, with or without fold
  r = bv_constant(value, width);

  if (bits == 0)
    return r;

  value = (uint64_t) r;

  r = bv_new(width);

  i = 0;

  while (i < width) {
    if (i < bits)
      bv_set(r, i, aig_input());
    else
      bv_set(r, i, bv_lit((uint64_t*) value, i));

    i = i + 1;
  }

  return bv_intern(r);
}

uint64_t* count_formula(uint64_t root, uint64_t* ledger) {
  uint64_t* count;
  uint64_t whether;
  uint64_t inputs;
  uint64_t i;
  uint64_t n;

  // the number of worlds, over all bits counted over, in which root is true.
  // The loop counts over the variables of the formula of root's cone, of
  // which the inputs are bits counted over and all others are determined by
  // them; every bit counted over that the cone does not reach doubles the
  // count. The regions that the loop found full are entered in the ledger
  // of paths given, each as a region that is larger by the bits not reached.

  if (root == AIG_FALSE)
    return new_count(0);

  if (root == AIG_TRUE) {
    *(ledger + bits_over) = *(ledger + bits_over) + 1;

    return count_of_power(bits_over);
  }

  sat_calls = sat_calls + 1;

  if (solving_by_loop == 0) {
    // by truth table: its rows are worlds of the inputs of the formula

    n = table(root, 0);

    count = new_count(n);

    if (n > 0)
      *(count + 1) = *(count + 1) + bits_over - table_inputs;

    i = 0;

    while (n > 0) {
      if (n % 2 == 1)
        *(ledger + i + bits_over - table_inputs) = *(ledger + i + bits_over - table_inputs) + 1;

      n = n / 2;

      i = i + 1;
    }

    return count;
  }

  cnf_build(root);

  cnf_solver(root);

  whether = asking_whether;

  asking_whether = 0;

  solve();

  asking_whether = whether;

  sat_total_variables = sat_total_variables + number_of_variables;
  sat_total_clauses   = sat_total_clauses + number_of_clauses;
  sat_total_conflicts = sat_total_conflicts + empty_regions;
  sat_total_decisions = sat_total_decisions + undecided_regions;

  measure_question();

  if (number_of_variables > sat_max_variables)
    sat_max_variables = number_of_variables;

  if (ledgers_account() == 0) {
    printf("%s: the ledger of a count does not account for all worlds\n", selfie_name);

    exit(EXITCODE_SYSTEMERROR);
  }

  inputs = 0;

  i = 0;

  while (i < cone_size) {
    n = *(cone_nodes + i);

    if (aig_is_input(n))
      if (2 * n != aig_zero)
        // the input that stands for false is no bit counted over
        inputs = inputs + 1;

    i = i + 1;
  }

  if (inputs > bits_over) {
    printf("%s: a formula has %lu open bits, %lu are counted over\n", selfie_name, inputs, bits_over);

    exit(EXITCODE_SYSTEMERROR);
  }

  count = count_of_ledger(ledger_full);

  if (count_mantissa(count) > 0)
    *(count + 1) = *(count + 1) + bits_over - inputs;

  i = 0;

  while (i <= inputs) {
    // a full region has no more open variables than the formula has inputs
    *(ledger + i + bits_over - inputs) = *(ledger + i + bits_over - inputs) + *(ledger_full + i);

    i = i + 1;
  }

  while (i <= number_of_variables) {
    if (*(ledger_full + i) > 0) {
      printf("%s: a full region of a formula has more open variables than the formula has inputs\n", selfie_name);

      exit(EXITCODE_SYSTEMERROR);
    }

    i = i + 1;
  }

  return count;
}

uint64_t paths_account() {
  uint64_t exponent;
  uint64_t regions;

  // every world is in exactly one region of the ledger of paths: two
  // regions of a size are one region of the next size, from the smallest
  // up, and what is left is one region of all worlds

  regions = 0;

  exponent = 0;

  while (exponent < bits_over) {
    regions = regions
      + *(paths_bad + exponent)
      + *(paths_halted + exponent)
      + *(paths_constrained + exponent)
      + *(paths_open + exponent);

    if (regions % 2 == 1)
      return 0;

    regions = regions / 2;

    exponent = exponent + 1;
  }

  regions = regions
    + *(paths_bad + exponent)
    + *(paths_halted + exponent)
    + *(paths_constrained + exponent)
    + *(paths_open + exponent);

  return regions == 1;
}

void print_path_ledger() {
  // where every world went: the conservation law of the loop on a model

  printf("%s: ledger of paths: ", selfie_name);
  print_count(count_of_regions(paths_bad, bits_over));
  printf(" bad, ");
  print_count(count_of_regions(paths_halted, bits_over));
  printf(" halted, ");
  print_count(count_of_regions(paths_constrained, bits_over));
  printf(" constrained, ");
  print_count(count_of_regions(paths_open, bits_over));
  printf(" open: ");

  if (paths_account())
    printf("all ");
  else
    printf("ledger error: not all ");

  print_count(count_of_power(bits_over));
  printf(" worlds\n");

  if (paths_account() == 0)
    exit(EXITCODE_SYSTEMERROR);
}

void print_path_count() {
  uint64_t* total;
  uint64_t* top;

  // the count is between the worlds found and the worlds found plus the
  // worlds on paths that reached the bound

  total = count_of_power(bits_over);

  printf("%s: count ", selfie_name);
  print_count(path_found);

  if (count_mantissa(path_open) > 0) {
    top = new_count(0);

    count_add(top, path_found);
    count_add(top, path_open);

    printf(" to ");
    print_count(top);
  } else
    top = path_found;

  printf(" of ");
  print_count(total);
  printf(" worlds, entropy ");
  print_entropy(path_found);

  if (top != path_found) {
    printf(" to ");
    print_entropy(top);
  }

  printf(" of ");
  print_entropy(total);
  printf(" bits\n");
}

void print_bmc_statistics() {
  print_lemmas();

  print_cut();

  print_measures();


  printf("%s: %lu and-nodes over %lu inputs, %lu bit vectors, %lu array nodes\n", selfie_name,
    aig_ands, aig_inputs, bv_count, arr_count - 1);
  printf("%s: %lu paths forked, %lu paths at most, %lu paths halted\n", selfie_name,
    forked_paths, max_paths, halted_paths);

  printf("%s: %lu SAT calls with %lu variables at most, %lu clauses, %lu decisions, and %lu conflicts in total\n", selfie_name,
    sat_calls, sat_max_variables, sat_total_clauses, sat_total_decisions, sat_total_conflicts);

  if (path_joins)
    printf("%s: %lu paths joined\n", selfie_name, joined_paths);

  if (solving_by_loop == 0)
    printf("%s: %lu rows of truth tables\n", selfie_name, table_rows);

  if (blast_asks)
    printf("%s: %lu words asked, %lu are constants\n", selfie_name, words_asked, words_answered);

  if (dimacs_prefix != (char*) 0)
    printf("%s: %lu CNF files written with prefix %s\n", selfie_name, dimacs_files, dimacs_prefix);
}

void frame_states(uint64_t* states, uint64_t steps) {
  uint64_t i;

  // the states of a frame after so many steps: a state without next has the
  // value given in the first frame only, and is open in the others

  i = 0;

  while (i < number_of_slots) {
    if (and(steps > 0, *(open_slots + i)))
      // see state_value
      *(sym_states + *(slot_nids + i)) = 0;
    else
      *(sym_states + *(slot_nids + i)) = *(states + i);

    i = i + 1;
  }
}

void keep_states(uint64_t* successor, uint64_t* states) {
  uint64_t i;

  // the slot of a state without next keeps what it has, which is read in the
  // first frame only, see frame_states

  i = 0;

  while (i < number_of_slots) {
    if (*(successor + i) == 0)
      *(successor + i) = *(states + i);

    i = i + 1;
  }
}

// -----------------------------------------------------------------
// --------------------------- IDENTITY ----------------------------
// -----------------------------------------------------------------

void save_model(uint64_t* model) {
  // the parser's and the symbolic evaluator's tables are per model

  *model       = (uint64_t) nid_lines;
  *(model + 1) = (uint64_t) init_lines;
  *(model + 2) = nid_limit;
  *(model + 3) = max_nid;
  *(model + 4) = (uint64_t) sym_values;
  *(model + 5) = (uint64_t) sym_stamps;
  *(model + 6) = (uint64_t) sym_states;
  *(model + 7) = (uint64_t) sym_nexts;
  *(model + 8) = (uint64_t) sym_bases;
  *(model + 9) = (uint64_t) sym_free;
  *(model + 10) = (uint64_t) model_name;

  // and what the concrete evaluator needs per model

  *(model + 11) = (uint64_t) SID_BOOLEAN;
  *(model + 12) = (uint64_t) SID_INPUT_BUFFER;
  *(model + 13) = (uint64_t) SID_CODE_STATE;
  *(model + 14) = (uint64_t) uninitialized_states;
  *(model + 15) = (uint64_t) pc_state_nid;

  *(model + 16) = (uint64_t) next_lines;
  *(model + 17) = (uint64_t) state_lines;
  *(model + 18) = (uint64_t) property_lines;
  *(model + 19) = number_of_next_lines;
  *(model + 20) = number_of_state_lines;
  *(model + 21) = number_of_property_lines;
}

void restore_model(uint64_t* model) {
  nid_lines  = (uint64_t*) *model;
  init_lines = (uint64_t*) *(model + 1);
  nid_limit  = *(model + 2);
  max_nid    = *(model + 3);
  sym_values = (uint64_t*) *(model + 4);
  sym_stamps = (uint64_t*) *(model + 5);
  sym_states = (uint64_t*) *(model + 6);
  sym_nexts  = (uint64_t*) *(model + 7);
  sym_bases  = (uint64_t*) *(model + 8);
  sym_free   = (uint64_t*) *(model + 9);
  model_name = (char*) *(model + 10);

  SID_BOOLEAN      = (uint64_t*) *(model + 11);
  SID_INPUT_BUFFER = (uint64_t*) *(model + 12);
  SID_CODE_STATE   = (uint64_t*) *(model + 13);

  uninitialized_states = (uint64_t*) *(model + 14);

  pc_state_nid = (uint64_t*) *(model + 15);

  next_lines     = (uint64_t*) *(model + 16);
  state_lines    = (uint64_t*) *(model + 17);
  property_lines = (uint64_t*) *(model + 18);

  number_of_next_lines     = *(model + 19);
  number_of_state_lines    = *(model + 20);
  number_of_property_lines = *(model + 21);
}

void assume(uint64_t l) {
  if (number_of_assumptions == assumption_capacity) {
    if (assumption_capacity == 0)
      assumption_capacity = 64;
    else
      assumption_capacity = 2 * assumption_capacity;

    assumptions = grow_words(assumptions, number_of_assumptions, assumption_capacity);
  }

  *(assumptions + number_of_assumptions) = l;

  number_of_assumptions = number_of_assumptions + 1;
}

uint64_t aig_evaluate(uint64_t l) {
  uint64_t top;
  uint64_t e;
  uint64_t n;
  uint64_t child;
  uint64_t value;

  // value of any literal under the most recent model, whose inputs outside
  // of the solved cone are false; evaluates nodes outside of that cone

  if (eval_capacity < aig_nodes) {
    eval_capacity = aig_capacity;

    eval_marks  = zmalloc(eval_capacity * sizeof(uint64_t));
    eval_values = zmalloc(eval_capacity * sizeof(uint64_t));
    eval_stack  = zmalloc(3 * eval_capacity * sizeof(uint64_t));

    // no node is marked as evaluated
    eval_id = 1;
  }

  if (l / 2 == 0)
    return l % 2;

  // values are valid for one model, the caller advances eval_id per model

  *eval_stack = 2 * (l / 2);

  top = 1;

  while (top > 0) {
    top = top - 1;

    e = *(eval_stack + top);

    n = e / 2;

    if (*(eval_marks + n) != eval_id) {
      value = 2;

      if (not(model_is_trivial))
        if (*(aig_mark + n) == cone_id)
          value = *(cone_values + *(aig_var + n));

      if (value == 2) {
        if (aig_is_input(n))
          value = 0;
        else if (e % 2) {
          // both children are evaluated

          child = *(aig_left + n);

          value = (*(eval_values + child / 2) + child % 2) % 2;

          child = *(aig_right + n);

          value = value * ((*(eval_values + child / 2) + child % 2) % 2);
        } else {
          *(eval_stack + top) = e + 1;

          top = top + 1;

          child = *(aig_left + n) / 2;

          if (*(eval_marks + child) != eval_id) {
            *(eval_stack + top) = 2 * child;

            top = top + 1;
          }

          child = *(aig_right + n) / 2;

          if (*(eval_marks + child) != eval_id) {
            *(eval_stack + top) = 2 * child;

            top = top + 1;
          }
        }
      }

      if (value != 2) {
        *(eval_values + n) = value;
        *(eval_marks + n)  = eval_id;
      }
    }
  }

  return (*(eval_values + l / 2) + l % 2) % 2;
}

void sym_step_frame() {
  uint64_t nid;
  uint64_t* line;

  // one frame of the current model on its current states, the states advance

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_NEXT)
        *(sym_nexts + nid) = sym_eval(get_arg2(line));

    nid = nid + 1;
  }

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_NEXT)
        *(sym_states + get_nid(get_arg1(line))) = *(sym_nexts + nid);

    nid = nid + 1;
  }
}

void sym_assume_frame() {
  uint64_t nid;
  uint64_t* line;

  // one frame of the current model on its current states: the constraints
  // and the absence of bad states become assumptions, the states advance

  sym_frame = sym_frame + 1;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED) {
      if (get_op(line) == OP_CONSTRAINT)
        assume(aig_cofactor(sym_bit(get_arg1(line))));
      else if (get_op(line) == OP_BAD)
        assume(aig_cofactor(aig_not(sym_bit(get_arg1(line)))));
    }

    nid = nid + 1;
  }

  sym_step_frame();
}

uint64_t evaluate_path() {
  uint64_t nid;
  uint64_t k;
  uint64_t i;

  // k steps of the first model and then k steps of the second on the
  // current path, from free states: returns PATH_INFEASIBLE if the path
  // violates a constraint of the first model or reaches one of its bad
  // states, PATH_SPLIT if a choice depends on a literal the path does
  // not decide yet, and PATH_COMPLETE otherwise

  pending_split = 0;

  number_of_assumptions = 0;

  restore_model(first_model);

  nid = 1;

  while (nid <= max_nid) {
    *(sym_states + nid) = *(sym_bases + nid);

    nid = nid + 1;
  }

  i = 0;

  k = 0;

  while (k < max_steps) {
    sym_assume_frame();

    while (i < number_of_assumptions) {
      if (*(assumptions + i) == AIG_FALSE)
        return PATH_INFEASIBLE;

      i = i + 1;
    }

    if (pending_split != 0)
      return PATH_SPLIT;

    k = k + 1;
  }

  // the path may assume what the first model assumes

  i = 0;

  while (i < number_of_assumptions) {
    if (not(assume_literal(*(assumptions + i))))
      return PATH_INFEASIBLE;

    i = i + 1;
  }

  // hand the states over by name, its constraints and bad states do not
  // matter for the second model

  nid = 1;

  while (nid <= *(second_model + 3)) {
    if (*(state_map + nid) != 0)
      *((uint64_t*) *(second_model + 6) + nid) = *(sym_states + *(state_map + nid));

    nid = nid + 1;
  }

  restore_model(second_model);

  k = 0;

  while (k < max_steps) {
    sym_frame = sym_frame + 1;

    sym_step_frame();

    if (pending_split != 0)
      return PATH_SPLIT;

    k = k + 1;
  }

  return PATH_COMPLETE;
}

uint64_t bv_evaluate(uint64_t* a) {
  uint64_t i;
  uint64_t value;

  // value of any bit vector under the most recent model

  i     = *a;
  value = 0;

  while (i > 0) {
    i = i - 1;

    value = value * 2 + aig_evaluate(bv_lit(a, i));
  }

  return value;
}

uint64_t solve_on_path(uint64_t goal) {
  uint64_t selected;
  uint64_t violated;
  uint64_t i;
  uint64_t n;

  // is goal satisfiable together with what the path assumes? Starts
  // without the path and adds what a model of goal violates, until there
  // is no model, or a model that satisfies all the path assumes

  selected = AIG_TRUE;

  while (1) {
    if (not(aig_solve(aig_and(selected, goal))))
      return 0;

    solver_conflicts = solver_conflicts + empty_regions;

    eval_id = eval_id + 1;

    violated = 0;

    i = 0;

    while (i < assumed_count) {
      n = *(assumed_nodes + i);

      if (aig_evaluate(2 * n) != (*(aig_assumed + n) == 1)) {
        if (*(aig_assumed + n) == 1)
          selected = aig_and(selected, 2 * n);
        else
          selected = aig_and(selected, 2 * n + 1);

        violated = violated + 1;
      }

      i = i + 1;
    }

    if (violated == 0)
      return 1;
  }
}

void check_state_at(uint64_t* line, uint64_t* index) {
  uint64_t nid;
  uint64_t* before;
  uint64_t* after;
  uint64_t difference;
  uint64_t mark;

  // on a complete path a state is restored, at an index if it is an
  // array, by construction if its values before and after are the same,
  // and otherwise if they cannot differ given what the path assumes;
  // reading an array at an index that may or may not be one that was
  // written splits the path, for this check only

  nid = get_nid(line);

  pending_split = 0;

  if (index == (uint64_t*) 0) {
    before = (uint64_t*) *(sym_bases + nid);
    after  = (uint64_t*) *(sym_states + nid);
  } else {
    before = arr_read(*(sym_bases + nid), index);
    after  = arr_read(*(sym_states + nid), index);
  }

  if (pending_split != 0) {
    difference = pending_split;

    mark = assumed_count;

    if (assume_literal(difference))
      check_state_at(line, index);

    undo_assumptions(mark);

    if (assume_literal(aig_not(difference)))
      check_state_at(line, index);

    undo_assumptions(mark);

    return;
  }

  if (before == after)
    return;

  // their difference as the path sees it

  difference = aig_cofactor(aig_not(bv_eq(before, after)));

  if (difference == AIG_FALSE)
    return;

  *(solved_paths + nid) = *(solved_paths + nid) + 1;

  deciding = 0;

  if (solve_on_path(difference)) {
    if (*(failed_paths + nid) == 0) {
      if (index == (uint64_t*) 0)
        printf("%s: %s is %lu instead of %lu on path %lu with\n", selfie_name, (char*) get_arg1(line),
          bv_evaluate(after), bv_evaluate(before), complete_paths);
      else
        printf("%s: %s[%lu] is %lu instead of %lu on path %lu with\n", selfie_name, (char*) get_arg1(line),
          bv_evaluate(index), bv_evaluate(after), bv_evaluate(before), complete_paths);

      restore_model(first_model);

      sym_block_model(32);

      restore_model(second_model);
    }

    *(failed_paths + nid) = *(failed_paths + nid) + 1;

    counterexamples = counterexamples + 1;
  }

  deciding = 1;
}

void check_state(uint64_t* line) {
  uint64_t nid;
  uint64_t a;

  // an array that is the array before with elements written is restored
  // iff it is at all indices written, any other array iff it is at a
  // free index

  nid = get_nid(line);

  if (*(sym_states + nid) == *(sym_bases + nid))
    return;

  if (is_bitvector(get_sid(line))) {
    check_state_at(line, (uint64_t*) 0);

    return;
  }

  a = *(sym_states + nid);

  while (*(arr_kind + a) == ARR_WRITE)
    a = *(arr_x + a);

  if (a == *(sym_bases + nid)) {
    a = *(sym_states + nid);

    while (*(arr_kind + a) == ARR_WRITE) {
      check_state_at(line, (uint64_t*) *(arr_y + a));

      a = *(arr_x + a);
    }
  } else {
    if (*(difference_indices + nid) == 0)
      *(difference_indices + nid) = (uint64_t) bv_fresh(eval_array_size(get_sid(line)));

    check_state_at(line, (uint64_t*) *(difference_indices + nid));
  }
}

void check_path() {
  uint64_t nid;
  uint64_t* line;

  // every state must be back at its initial value

  complete_paths = complete_paths + 1;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE)
        check_state(line);

    nid = nid + 1;
  }
}

void prove_paths() {
  uint64_t mark;
  uint64_t outcome;
  uint64_t split;

  // depth-first over all paths: a path that is not decided yet is split
  // on the first literal it does not decide; stops at the first path on
  // which a state is not restored, unless all are asked for

  if (stop_at_first)
    if (counterexamples > 0)
      return;

  mark = assumed_count;

  outcome = evaluate_path();

  if (outcome == PATH_SPLIT) {
    split = pending_split;

    outcome = assumed_count;

    if (assume_literal(split))
      prove_paths();
    else
      infeasible_paths = infeasible_paths + 1;

    undo_assumptions(outcome);

    if (assume_literal(aig_not(split)))
      prove_paths();
    else
      infeasible_paths = infeasible_paths + 1;
  } else if (outcome == PATH_COMPLETE) {
    check_path();

    if (verbose)
      if (complete_paths % 1000 == 0)
        printf("%s: %lu paths complete, %lu infeasible, %lu and-nodes\n", selfie_name, complete_paths, infeasible_paths, aig_ands);
  } else
    infeasible_paths = infeasible_paths + 1;

  undo_assumptions(mark);
}

uint64_t prove_identity() {
  uint64_t nid;
  uint64_t* line;
  uint64_t* other;
  uint64_t failed;
  uint64_t proven;

  // proves that the second model undoes the first: from any state that
  // satisfies the constraints of the first model and is not bad, k steps of
  // the first followed by k steps of the second lead back to that state.
  // All states are free, the models share their states by name. The proof
  // is by cases: every choice in the models, between instructions, between
  // aliased and distinct registers and addresses, between taken and not
  // taken, splits the path, and on a path without choices most states are
  // restored by construction. Returns the number of states for which a
  // counterexample exists.

  printf("%s: ********************************************************************************\n", selfie_name);

  if (max_steps == 0)
    max_steps = 1;

  first_model  = zmalloc(MODEL_RECORD_SIZE * sizeof(uint64_t));
  second_model = zmalloc(MODEL_RECORD_SIZE * sizeof(uint64_t));

  sym_init(1);

  save_model(first_model);

  // the second model

  nid_lines  = (uint64_t*) 0;
  init_lines = (uint64_t*) 0;
  nid_limit  = 0;
  max_nid    = 0;

  number_of_sorts       = 0;
  number_of_states      = 0;
  number_of_inits       = 0;
  number_of_nexts       = 0;
  number_of_bads        = 0;
  number_of_constraints = 0;

  model_name = second_model_name;

  parse_model();

  sym_values = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_stamps = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_states = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_nexts  = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_bases  = zmalloc((max_nid + 1) * sizeof(uint64_t));
  sym_free   = zmalloc((max_nid + 1) * sizeof(uint64_t));

  state_map          = zmalloc((max_nid + 1) * sizeof(uint64_t));
  difference_indices = zmalloc((max_nid + 1) * sizeof(uint64_t));
  solved_paths       = zmalloc((max_nid + 1) * sizeof(uint64_t));
  failed_paths       = zmalloc((max_nid + 1) * sizeof(uint64_t));

  save_model(second_model);

  // the states of the second model are the states of the first by name

  nid = 1;

  while (nid <= *(second_model + 3)) {
    restore_model(second_model);

    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE) {
        restore_model(first_model);

        other = find_state((char*) get_arg1(line));

        if (other == UNUSED) {
          printf("%s: state %s of %s is not in %s\n", selfie_name, (char*) get_arg1(line), second_model_name, model_name);

          exit(EXITCODE_BADARGUMENTS);
        }

        *(state_map + nid) = get_nid(other);

        *((uint64_t*) *(second_model + 8) + nid) = *(sym_bases + get_nid(other));
      }

    nid = nid + 1;
  }

  deciding = 1;

  prove_paths();

  deciding = 0;

  restore_model(second_model);

  printf("%s: %s and then %s on %lu paths, %lu more are infeasible, steps: %lu\n", selfie_name,
    (char*) *(first_model + 10), model_name, complete_paths, infeasible_paths, max_steps);
  printf("%s: %lu and-nodes over %lu inputs, %lu SAT calls with %lu variables at most and %lu conflicts in total\n", selfie_name,
    aig_ands, aig_inputs, sat_calls, sat_max_variables, solver_conflicts);

  failed = 0;
  proven = 0;

  nid = 1;

  while (nid <= max_nid) {
    line = line_of_nid(nid);

    if (line != UNUSED)
      if (get_op(line) == OP_STATE) {
        if (*(failed_paths + nid) > 0) {
          printf("%s: %s is not restored on %lu paths\n", selfie_name, (char*) get_arg1(line), *(failed_paths + nid));

          failed = failed + 1;
        } else if (counterexamples == 0) {
          if (*(solved_paths + nid) == 0)
            printf("%s: %s is restored, by construction on all paths\n", selfie_name, (char*) get_arg1(line));
          else
            printf("%s: %s is restored, by construction on all but %lu paths, proven by CDCL\n", selfie_name,
              (char*) get_arg1(line), *(solved_paths + nid));

          proven = proven + 1;
        }
      }

    nid = nid + 1;
  }

  if (failed == 0)
    printf("%s: %s after %s is the identity on all %lu states, steps: %lu\n", selfie_name,
      second_model_name, (char*) *(first_model + 10), proven, max_steps);
  else
    printf("%s: %s after %s is not the identity: %lu states are not restored on the paths taken\n", selfie_name,
      second_model_name, (char*) *(first_model + 10), failed);

  return failed;
}

// -----------------------------------------------------------------
// ----------------------------- MAIN ------------------------------
// -----------------------------------------------------------------

uint64_t set_switch(char* name, uint64_t value) {
  // a switch is a rule of the bracket or of the estimate, on or off

  if (string_compare(name, "propagate")) {
    bracket_propagates = value;

    if (value == 0)
      // watching is a way of propagating: without the one, not the other
      bracket_watches = 0;
  } else if (string_compare(name, "pure"))
    bracket_pure = value;
  else if (string_compare(name, "learn"))
    bracket_learns = value;
  else if (string_compare(name, "reduce"))
    bracket_reduces = value;
  else if (string_compare(name, "watch"))
    bracket_watches = value;

  else if (string_compare(name, "fold"))
    blast_folds = value;
  else if (string_compare(name, "hash"))
    blast_hashes = value;
  else if (string_compare(name, "cancel"))
    blast_cancels = value;
  else if (string_compare(name, "ask"))
    blast_asks = value;
  else if (string_compare(name, "choice"))
    cnf_chooses = value;
  else if (string_compare(name, "cone"))
    path_cones = value;
  else if (string_compare(name, "join"))
    path_joins = value;
  else if (string_compare(name, "fork"))
    path_forks = value;
  else if (string_compare(name, "loop"))
    solving_by_loop = value;
  else if (string_compare(name, "wait"))
    path_waits = value;
  else if (string_compare(name, "prove"))
    path_proves = value;
  else if (string_compare(name, "frames"))
    path_frames = value;
  else if (string_compare(name, "again"))
    path_again = value;
  else if (string_compare(name, "jump"))
    estimate_jumps = value;
  else if (string_compare(name, "branch"))
    estimate_branches = value;
  else if (string_compare(name, "phase"))
    estimate_phases = value;
  else if (string_compare(name, "reach"))
    estimate_reaches = value;
  else if (string_compare(name, "conditions"))
    frames_compares = value;
  else if (string_compare(name, "restart"))
    estimate_restarts = value;
  else if (string_compare(name, "carry"))
    carrying = value;
  else
    return 0;

  return 1;
}

uint64_t bitr_formula(uint64_t whether) {
  uint64_t referring;

  // -cnf formula { -first | -count | -reference | -O0 | -O switch | -no switch | -limits restart reduce | -trace file }

  if (number_of_remaining_arguments() == 0)
    return EXITCODE_BADARGUMENTS;

  load_formula(get_argument());

  referring = 0;

  asking_whether = whether;

  while (number_of_remaining_arguments() > 0) {
    get_argument();

    if (string_compare(argument, "-first"))
      asking_whether = 1;
    else if (string_compare(argument, "-count"))
      asking_whether = 0;
    else if (string_compare(argument, "-reference"))
      referring = 1;
    else if (string_compare(argument, "-O0")) {
      bracket_propagates = 0;
      bracket_pure       = 0;
      bracket_learns     = 0;
      bracket_reduces    = 0;
      bracket_watches    = 0;

      estimate_branches = 0;
      estimate_phases   = 0;
      estimate_restarts = 0;
      estimate_jumps    = 0;

      carrying = 0;
    } else if (string_compare(argument, "-O")) {
      if (number_of_remaining_arguments() == 0)
        return EXITCODE_BADARGUMENTS;

      if (set_switch(get_argument(), 1) == 0)
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-no")) {
      if (number_of_remaining_arguments() == 0)
        return EXITCODE_BADARGUMENTS;

      if (set_switch(get_argument(), 0) == 0)
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-limits")) {
      // when to restart first and when to forget first, for testing
      if (number_of_remaining_arguments() < 2)
        return EXITCODE_BADARGUMENTS;

      first_restart_limit = atoi(get_argument());
      first_reduce_limit  = atoi(get_argument());
    } else if (string_compare(argument, "-trace")) {
      if (number_of_remaining_arguments() == 0)
        return EXITCODE_BADARGUMENTS;

      trace_name = get_argument();
    } else
      return EXITCODE_BADARGUMENTS;
  }

  printf("%s: ********************************************************************************\n", selfie_name);

  if (referring)
    formula_reference();
  else
    loop();

  printf("%s: ################################################################################\n", selfie_name);

  return EXITCODE_NOERROR;
}

uint64_t bitr() {
  char* symbol;
  uint64_t index;
  uint64_t i;

  if (number_of_remaining_arguments() == 0)
    return EXITCODE_BADARGUMENTS;

  model_name = get_argument();

  if (string_compare(model_name, "-sat"))
    // the loop on a formula, asking whether
    return bitr_formula(1);
  else if (string_compare(model_name, "-cnf"))
    // the loop on a formula, asking how many unless told otherwise
    return bitr_formula(0);

  while (number_of_remaining_arguments() > 0) {
    get_argument();

    if (string_compare(argument, "-bmc")) {
      checking_bmc = 1;

      if (number_of_remaining_arguments() > 0)
        max_steps = atoi(get_argument());
      else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-identity")) {
      if (number_of_remaining_arguments() > 0)
        second_model_name = get_argument();
      else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-all"))
      stop_at_first = 0;
    else if (string_compare(argument, "-count")) {
      // with -bmc: count the worlds that reach a bad state, over the bits declared
      counting_paths = 1;

      stop_at_first = 0;
    } else if (string_compare(argument, "-loops"))
      // with -bmc: say where a path is at a value of the state again, and what it wrote since
      loops_name = get_argument();
    else if (string_compare(argument, "-cut")) {
      // with -bmc: where the state has the value, go on from any state that the lemmas allow
      // more than once for more than one cut, by the same state
      cut_name = get_argument();

      add_cut(atoi(get_argument()));
    } else if (string_compare(argument, "-lemmas"))
      // with -bmc: a constraint is a lemma, and a world that violates it is printed
      checking_lemmas = 1;
    else if (string_compare(argument, "-proof")) {
      // with -bmc and the switch frames: write the lemmas of a proof as lines that may follow the model's
      if (number_of_remaining_arguments() > 0)
        proof_name = get_argument();
      else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-goals"))
      // with -bmc: print the paths at the bound, each with one of its worlds
      reporting_goals = 1;
    else if (string_compare(argument, "-ledger")) {
      // with -bmc and -count: count the worlds that reach no bad state as well
      counting_paths = 1;
      keeping_ledger = 1;

      stop_at_first = 0;
    }
    else if (string_compare(argument, "-v")) {
      verbose = verbose + 1;

      printing_worlds = 1;
    } else if (string_compare(argument, "-over")) {
      if (number_of_remaining_arguments() < 3)
        return EXITCODE_BADARGUMENTS;

      symbol = get_argument();
      index  = atoi(get_argument());

      declare_over(symbol, index, atoi(get_argument()));
    } else if (string_compare(argument, "-fix")) {
      if (number_of_remaining_arguments() < 3)
        return EXITCODE_BADARGUMENTS;

      symbol = get_argument();
      index  = atoi(get_argument());

      declare_fixed(symbol, index, atoi(get_argument()));
    } else if (string_compare(argument, "-zero")) {
      if (number_of_remaining_arguments() == 0)
        return EXITCODE_BADARGUMENTS;

      declare_zero(get_argument());
    } else if (string_compare(argument, "-O")) {
      // a switch of the loop, on
      if (number_of_remaining_arguments() == 0)
        return EXITCODE_BADARGUMENTS;

      if (set_switch(get_argument(), 1) == 0)
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-no")) {
      // a switch of the loop, off
      if (number_of_remaining_arguments() == 0)
        return EXITCODE_BADARGUMENTS;

      if (set_switch(get_argument(), 0) == 0)
        return EXITCODE_BADARGUMENTS;
    }
    else if (string_compare(argument, "-w")) {
      if (number_of_remaining_arguments() > 0)
        witness_file = get_argument();
      else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-dimacs")) {
      if (number_of_remaining_arguments() > 1) {
        dimacs_prefix = get_argument();
        dimacs_limit  = atoi(get_argument());
      } else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-l")) {
      if (number_of_remaining_arguments() > 0)
        binary_file = get_argument();
      else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-i")) {
      if (number_of_remaining_arguments() > 0)
        input_file = get_argument();
      else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-k")) {
      if (number_of_remaining_arguments() > 0)
        max_steps = atoi(get_argument());
      else
        return EXITCODE_BADARGUMENTS;
    } else if (string_compare(argument, "-p"))
      printing_pc = 1;
    else
      return EXITCODE_BADARGUMENTS;
  }

  // concrete simulation: inputs and states are values, not symbols
  inputs_are_symbolic = 0;
  states_are_symbolic = 0;

  parse_model();

  if (second_model_name != (char*) 0) {
    if (prove_identity() > 0)
      return EXITCODE_SYSTEMERROR;

    printf("%s: ################################################################################\n", selfie_name);

    return EXITCODE_NOERROR;
  }

  init_states();

  if (number_of_overs + number_of_fixed + number_of_zeros > 0)
    // counting by the reference: the input buffer is a state as any other,
    // the world says what it holds
    SID_INPUT_BUFFER = UNUSED;

  if (binary_file != (char*) 0)
    load_binary(binary_file);

  if (input_file != (char*) 0)
    load_input(input_file);

  if (carrying == 2) {
    // by default only without fork: the questions of an unrolled model are
    // its frames, each the one before and a step more, while the guards of
    // forked paths are built again at every step and share little
    if (path_forks)
      carrying = 0;
    else
      carrying = 1;
  }

  if (path_frames)
    if (or(or(solving_by_loop == 0, cut_name != (char*) 0), or(counting_paths, number_of_overs + number_of_fixed + number_of_zeros > 0))) {
      // a question of frames goes to the loop, and lemmas are about any state
      printf("%s: frames is not used without loop, or with a cut, a count, or declared states\n", selfie_name);

      return EXITCODE_BADARGUMENTS;
    }

  if (path_proves)
    if (or(or(path_waits, cut_name != (char*) 0), or(counting_paths, number_of_overs + number_of_fixed + number_of_zeros > 0))) {
      // the paths must be in step, and any state must be any state
      printf("%s: prove is not used with wait, a cut, a count, or declared states\n", selfie_name);

      return EXITCODE_BADARGUMENTS;
    }

  if (counting_paths) {
    // counting by the model checker needs the model checker and what to count over
    if (checking_bmc == 0)
      return EXITCODE_BADARGUMENTS;

    if (number_of_overs + number_of_fixed + number_of_zeros == 0)
      return EXITCODE_BADARGUMENTS;

    // a count needs a formula of its own for every question
    carrying = 0;
  }

  if (checking_bmc)
    if (number_of_overs + number_of_fixed + number_of_zeros > 0) {
      // the model checker on the worlds declared
      collect_lines();

      check_declarations();

      printf("%s: %lu bits are open\n", selfie_name, bits_over);

      path_found = new_count(0);
      path_open  = new_count(0);

      paths_bad         = zmalloc((bits_over + 1) * sizeof(uint64_t));
      paths_halted      = zmalloc((bits_over + 1) * sizeof(uint64_t));
      paths_constrained = zmalloc((bits_over + 1) * sizeof(uint64_t));
      paths_open        = zmalloc((bits_over + 1) * sizeof(uint64_t));

      bmc();

      print_bmc_statistics();

      printf("%s: ################################################################################\n", selfie_name);

      return EXITCODE_NOERROR;
    }

  if (number_of_overs + number_of_fixed + number_of_zeros > 0) {
    collect_lines();

    check_declarations();

    // the reference enumerates
    if (bits_over > MAX_BITS_OVER) {
      printf("%s: %lu bits are more than the %lu the reference counts over\n", selfie_name, bits_over, MAX_BITS_OVER);

      exit(EXITCODE_BADARGUMENTS);
    }

    take_snapshot();

    printf("%s: counting over %lu bits:", selfie_name, bits_over);

    i = 0;

    while (i < number_of_overs) {
      printf(" %lu of %s[%lu]", *(over_bits + i), (char*) *(over_symbols + i), *(over_indices + i));

      i = i + 1;
    }

    printf("\n");

    printf("%s: ********************************************************************************\n", selfie_name);

    reference();

    printf("%s: ################################################################################\n", selfie_name);

    return EXITCODE_NOERROR;
  }

  if (checking_bmc) {
    bmc();

    print_bmc_statistics();
  } else {
    simulate();
  }

  printf("%s: ################################################################################\n", selfie_name);

  return EXITCODE_NOERROR;
}

int main(int argc, char** argv) {
  uint64_t exit_code;

  init_selfie((uint64_t) argc, (uint64_t*) argv);

  init_library();
  init_system();
  init_target();
  init_kernel();

  // the loader uses selfie's binary loader
  init_register();
  init_interpreter();
  init_disassembler();

  init_model();

  OP_OUTPUT = "output";

  init_aig();
  init_bit_vectors();
  init_arrays();

  cnf_clause = zmalloc(3 * sizeof(uint64_t));

  exit_code = bitr();

  return exit_selfie(exit_code, " model.btor2 [ -l binary ] [ -i file ] [ -k steps ] [ -p ]");
}
