# bitr: notebook

What was measured, what was tried and taken out again, and what is open. `bitr.md` is the story and stays short; this file is the record, and grows. A number here is from a native run on the machine the session had, and is to be measured again before it is cited.

## What was measured

- **A count needs its bits declared.** On the RISC-R model of an example `bitr -bmc -all` does not end: the file size is 64 open bits that the run never reads, and bitr enumerates their values. The reference refuses the model until every open state is declared, and then counts 3 of 256, the same as for RISC-U.
- **Open bits are not entropy.** The formulas that model checking the examples generates have up to 96 variables and at most 8 bits of entropy, a count of 255 of 2^90 worlds; propagation alone decides all but 7 regions.
- **Translated code costs time, not conflicts.** With rotor's model of `read` corrected, see `riscr.md`, bitr has a median of 2 conflicts on the examples as RISC-R and 2.5 as RISC-U. The slowest example still takes 37 seconds as RISC-R against 2 as RISC-U, for 3.4 times the instructions: the time is in building and evaluating paths.
- **What is hard for bitr today** (`examples/entropy`, each family with a size and a known count): paths, `branch` with 12 input bytes is 4,095 forks and 18 seconds without `join`; arithmetic, `factor` with two 24-bit primes has no answer in a minute; depth, `loop` costs RISC-R eight times what it costs RISC-U; and enumeration, `branch` with 2 bytes has 16,384 bad inputs that `-all` does not list in a minute, while the first takes a tenth of a second. The last is what counting by regions is for.
- **Learning helps counting; the heuristics do not help on pigeons.** Counting the pigeonhole formula with 7 pigeons takes 3,245 undecided regions without `learn` and 424 with it. Asking whether for 8 pigeons: 393 regions with `propagate`, `pure`, and `learn` in the order of the formula, 17,012 with `branch`, `phase`, `restart`, and `reduce` on as well, and 4,373 decisions for the CDCL solver that bitr had before.
- **The loop is a solver for model checking with `watch`.** The 431 formulas that bitr generates for three examples, up to 161,000 variables and 9 million clauses together, took the CDCL solver that bitr had before 27 seconds, reading them included. The loop without `watch` looks at every clause in every bracket and does not finish them in two minutes; with `watch` it takes 60 seconds and gives the same answer on every one. `jump` and `pure` make no difference to that time: these formulas are decided by propagation, and what is left of the factor of two is reading the formula and looking at every clause once.
- **The loop as bitr's only solver, against the CDCL solver it replaced:** `make bmc` takes 1 minute 25 seconds, about what it took; the slowest RISC-U example 3.5 seconds against 4.7; the proof that the inverse model undoes the model 19 seconds against 12.6 for one direction. With `pure` on the proof takes 57 seconds, since finding a pure literal looks at every clause in every bracket; `pure` helped on the pigeons only and is off unless asked for.
- **Counting by paths and regions, against listing and against the reference.** On the 13 symbolic examples that end on every input the model checker counts what the reference counts, as RISC-U and as RISC-R (`make count`). On the families it counts what they are built to have at sizes that neither the reference nor a list reaches: `branch` with 8 input bytes, 2^56 of 2^64 worlds, in 1.3 seconds, and with 12 bytes, 2^84 of 2^96, in 22 seconds, where listing gave no answer in a minute at 2 bytes and 16,384 inputs; `sum` with 16 bytes, 816 of 2^128 worlds, in a tenth of a second, where listing took 50 seconds. The time is the paths: 255 forks for 8 bytes of `branch`, 4,095 for 12, and one question to the loop per path and step with a bad state in reach. With `join`, the paths of `branch` that took the same number of branches are one path, since they are at the same instruction in the same step with the same counter: 78 forks and 66 joins for 12 bytes, 15 paths at most, 0.3 seconds instead of 24; 2^448 of 2^512 worlds for 64 bytes in 7.7 seconds, 2,080 forks and 69 paths at most. As RISC-R, 12 bytes take 1.5 seconds and 16 take 2.9; more than 16 reads do not fit the tape of rotor's default model. With `wait`, the two sides of every branch of `branch` are one path again a few instructions later: 13 forks and 2 paths at most for 12 bytes, 65 forks for 64 bytes, in 1.0 seconds instead of 8.9. As RISC-R, `wait` joins nothing more, 78 forks for 12 bytes with and without it, and takes twice the time: paths join only if they have taken the same number of branches, as they do without waiting. What keeps the others apart was not looked at; a translated program keeps a history of what it overwrites, which the two sides of a branch may leave at different lengths, and then the paths differ in more than data. On the symbolic examples `wait` is no gain: all 36 models give a bad state that replays with its number of instructions, the two RISC-U models with nested loops fork less (31 instead of 81 for three nested loops), and most others fork more and take longer, since a path that waits and is not joined is a path more: 68 forks instead of 7 for the Ackermann function, and up to 27 times the time, for the increasing loop as RISC-R. On the symbolic examples `join` changes little: paths are joined in one of the 18 only, three nested loops, 81 forks instead of 101, and the bad states found and the times are the same. `factor` with 2 bytes each counts 2 of 2^32 in 3.4 seconds and has no answer in two minutes with 3: that one is the loop's to get better at.
- **Where counting by the model checker stops today:** the examples that recurse on their input for thousands of instructions with dozens of paths alive. The model checker keeps every path's states of every step and runs out of memory on one of them as RISC-U; the reference answers with an interval in seconds. Halting is seen per path, by no state changing, not per world: on a model in which one input halts and the others go on, the model checker's interval is one world wider than the reference's.
- **The switches of the words are not equally optional.** On two models of one operator each, bitr finds the same bad inputs with and without `fold`, `hash`, and `cancel`, as many as the reference counts (`make words`): 128 pairs of bytes whose product is 143, 2 bytes that sum up to 77 within three steps; the sum is 143 and-nodes with `fold` and `hash` and 380 without. On a model of a binary, `hash` is an optimization: without it the division example has the same three bad inputs, and 111 more nodes of 49,121. `fold` alone is not: without it the same model runs out of memory in half a minute, since an address that is not known to be a constant makes every access to memory a choice over the whole segment, and no path forks, since the program counter is not known to be one of a few constants. That constants are known is what makes bitr's path-by-path checking possible at all; the row of symbolic execution in the table above is known constants together with the estimate. How they come to be known is a choice, see `ask` below. And `cancel` is what the proof of identity rests on: without it the proof does not end in two minutes, against 19 seconds, because the multiplications and divisions of an instruction and its inverse go to the loop instead of cancelling.
- **`fold` is an optimization of `ask`.** With `ask` and without `fold`, no constant is concluded while a formula is built, and the loop is asked about every word instead. The division example then has its three bad inputs again, in 1.0 s against 0.13 s: 785 words asked, 764 of them constants. Of the 36 models of the 18 symbolic examples, 34 give the answer they give with `fold`, the RISC-U ones in 2 to 10 times the time, the RISC-R ones in 18 to 130 times; the two, both RISC-R, have no answer in five minutes, where `fold` takes 2 and 40 seconds. With `fold`, `ask` rarely finds what `fold` does not see: 12 of 432 words asked in the nested recursion, 8 of 201 in the factorial, none in the other models, and where it has many words to ask about it costs up to six times the time. So it is off by default, and what it is for is the specification: `fold` is the rules that answer for free what the loop would answer.
- **Without `hash` a path is not seen to halt.** That no state changes is found by the next state being the same node as the state; without `hash` it is another node, and the checker goes on to its bound. The answers are the same.
- **`watch` on the pigeons:** counting 7 pigeons, 1.5 million clauses visited without it and 120,000 with it, for about the same regions.
- **A fork on half a choice lost worlds.** Where the next value of a state was a choice between constants on some ways and not a constant on another, the paths forked on the constants, and the worlds of the other way were on no path. No example had that, and `-ledger` would have shown it; it was found by reading.

## The yardstick, first run

`make yardstick`, 62 instances (6 formulas asked whether and how many, the 18 symbolic examples and 7 sizes of the families as RISC-U and as RISC-R), 20 seconds each, 24 minutes in all. No switch changes an answer.

| | default | no `watch` | no `join` | no `learn` | `wait` | `ask` | every other switch turned around |
| --- | --- | --- | --- | --- | --- | --- | --- |
| instances answered, of 62 | 60 | 53 | 58 | 56 | 60 | 59 | 60 |
| seconds on the 47 that all answer | 6.2 | 22.8 | 14.9 | 6.5 | 18.6 | 6.6 | 6.0 to 6.7 |

- **Three switches carry this yardstick:** `watch` (3.7 times the time and seven instances), `join` (2.4 times and both sizes of `branch` beyond 8 bytes), and `learn` (the four counts of `sum`). `wait` costs three times the time and answers nothing more.
- **Eight switches make no difference that can be told from noise:** `propagate`, `reduce`, `jump`, `branch`, `phase`, `restart`, `hash`, `cancel`, and `pure` turned on. By the rule of the process none of them has earned its place here. That says more about the yardstick than about them: the formulas that these models ask are too easy for a heuristic to matter, and `propagate` making no difference at all is to be looked at, since it should.
- **One switch loses where it should win:** without `branch`, `factor` with 2 bytes counts in 1.5 seconds instead of 3.8 as RISC-U and 2.5 instead of 4.4 as RISC-R.
- **Two instances have no answer in any column:** the nested recursion and `loop` with 64 iterations, both as RISC-R.
- **What it cannot say:** how bitr compares with anything else. The instances are bitr's own, and there is no other solver in the table.

## The others, first run

`make others` fetches kissat and cadical from GitHub and builds them, installs ganak from the Python package index, and runs them and bitr on formulas that were not written for bitr, the 85 of cadical's tests, and on the formulas that bitr's own model checker asks for `factor`, the hardest it has. 20 seconds each, 6.5 minutes in all.

- **Bitr agrees with the others.** On the 85 formulas of cadical's tests it says satisfiable where kissat and cadical do, and its count is ganak's count on all 83 that have a variable. That is the first check of the loop against solvers that bitr's author did not write.
- **On its hardest formula the loop looked like the bottleneck, and is not shown to be.** The formula that the model checker asks for `factor` with 3 bytes has 5,780 variables and 17,197 clauses: kissat answers in 12 seconds, cadical in 10, the loop not in 120. That was one run each, and luck; see the profile below.
- **These tests are too easy to rank anybody.** On the 87 formulas that all three answer, kissat takes 3.5 seconds, cadical 4.6, and bitr 14.9, most of which is starting a process 87 times. A set of formulas that takes the others seconds each is still missing; the hosts of the usual ones are not reachable from here.
- **A formula without variables has no answer.** `p cnf 0 0` and `p cnf 0 1` with the empty clause: bitr prints nothing. Open.
- **Bitr does not read the BTOR2 of others.** Of the first 300 of the 536 models that come with AVR (industrial, open source, and crafted hardware designs, as BTOR2), bitr parses 10. The others have a symbol after the operands without a semicolon, operators that rotor does not write, `redand`, `redor`, `redxor`, `zero`, `one`, `ones`, and in 62 files operands with a minus for their negation. What bitr reads is rotor's BTOR2. Open, and the condition for any model that was not written for bitr.
- **A model checker to compare with is still missing.** rIC3, first in the word-level track of the hardware model checking competition in 2024 and 2025, builds here; its bit-level engines and its portfolio have no answer in two minutes on the model of the division example, which bitr answers in 0.04 seconds, and its word-level bounded model checker needs a library of bitwuzla that was not built. One model and default options: that says that a model of a machine with memory is not what a hardware model checker is made for, and nothing about which of the two is better at what.

## A profile of the loop

Asked for by the gap on `factor`; what it found is about something else.

- **The formula of `factor` is satisfiable, and how long a solver takes for it is luck.** With seeds 1 to 5 kissat answers the formula of 3 bytes twice in 60 seconds, after 31 and 53 seconds; cadical with seeds 1 to 3 not at all; cadical without pre- and inprocessing (`--plain`) not in 150 seconds. The 12 and 10 seconds of the first run were seed 0. On the formula of 2 bytes kissat takes 0.2 to 1.3 seconds over eight seeds and cadical 0.4 to 1.2; the loop takes 1.2, once, since it has no seed. One run on a satisfiable formula ranks nobody, and `make others` does that; to be changed to several seeds, or to formulas that are not satisfiable.
- **On formulas that are not satisfiable the loop needs fewer empty regions than cadical without inprocessing, and takes longer for each.** Pigeons into holes, where the work does not depend on luck:

  | | cadical `--plain` | kissat | the loop |
  | --- | --- | --- | --- |
  | 9 into 8 | 0.43 s, 45,020 conflicts | 0.12 s, 10,737 | 1.73 s, 36,149 |
  | 10 into 9 | 9.6 s, 493,279 | 0.47 s, 27,359 | 20.3 s, 110,341 |
  | 11 into 10 | none in 60 s | 3.1 s, 147,461 | none in 60 s |

  The loop looks at 1,956 clauses per empty region for 9 pigeons and at 6,815 for 10. Kissat is in another class here, by what it does to the formula while it runs.
- **Where the time goes: 95% is `propagate` and what it calls.** For 10 pigeons, 752 million clauses looked at for 1.7 million implied literals, about 450 a literal, since about half of all learned clauses are kept and every one is watched by two literals.
- **Why: the limit of `reduce` grows by half every time.** So the clauses kept grow with the empty regions, and so does the cost of each. Tried in a copy, one line, not in the repository: with a limit that grows by 300 clauses each time, 9 pigeons take 0.70 seconds instead of 1.78 and 10 take 6.2 instead of 19.2, which is less than cadical `--plain` takes; with a limit that does not grow, neither ends in 90 seconds; with a limit that grows by an eighth, 1.05 and 12.2. The first limit, which `-limits` sets, makes no difference that is not noise. On the satisfiable formula of `factor` the times are 1.2, 2.1, 1.3, and 1.2 seconds, which is luck again.

## Does the number of unknown bits of a frame say what a search from it costs?

The question behind an oracle of entropy that steers a solver: start where the fewest bits are unknown. Asked of the backward checker that is parked at `62593875eecf`, built there with today's rotor, on two examples as RISC-R (`simple-assignment`, 376 instructions and 76 words of history at the bad state; `nested-if-else`, 462 and 95). The bad state is given, all of it, and some words of the history are made unknown; the checker runs the inverse model back to the initial state. Forward, with 64 bits unknown, both take 0.1 seconds. Seconds backward, the first example and the second:

| unknown words, counted from the top of the history | bits | seconds |
| --- | --- | --- |
| none | 0 | 0.1, 0.1 |
| the 1st; the 2nd; the 3rd; the 4th | 64 | 0.1 each, both |
| the 5th | 64 | 11.9, none in 60 |
| the 6th | 64 | 35.9, 44.9 |
| the 7th; the 8th; the 9th; the 10th | 64 | 0.1 each, both |
| the 1st to the 4th | 256 | 0.1, 0.2 |
| the 20th to the 23rd; the 40th to the 43rd | 256 | 0.1 to 0.2, both |
| the 6th to the 9th | 256 | 38.9, 49.1 |
| the 1st to the 5th | 320 | 17.5, none in 60 |
| the 1st to the 6th; to the 8th | 384; 512 | none in 120, none in 60 |

- **No.** With the same 64 bits unknown the search takes a tenth of a second or more than half a minute, and with four times as many a tenth of a second again. The 5th and the 6th word are addresses on the stack, 0xffffff98 and 0xffffff90; the others are values, flags, and a return address. A word that is used as an address and is not known makes every access through it a choice over the segment, millions of and-nodes; any other word costs a question or two.
- **And entropy, the real one, says even less.** Every row has entropy zero: the history is determined by the rest of the state, which is given. What costs is not what is undetermined but what the checker cannot see to be determined.
- **So** an oracle that counts unknown bits, or computes the entropy of a frame, would not steer anything here. What would is knowing which words are addresses and what they can be, which is the handling of memory that word-level solvers have, reads at unknown addresses as values with constraints instead of a choice over all cells, and the invariants of the translation, that a word popped is the word that was pushed. Neither is entropy.
- The table of November 26 in the parked notes has the first eight rows of this one, measured before rotor's model of `read` was fixed; the numbers changed little. What is new is the rows that vary which words are unknown and not how many.

## The limit of `reduce` grows by a step

In the repository since the profile above: the limit on remembered learned clauses grows by 300 each time some are forgotten (`REDUCE_STEP`), not by half of itself. Predicted: the instances of the yardstick that all columns answer stay within a tenth of their time, and the pigeons keep their gain; to be taken back if an instance takes more than one and a half times as long.

- **The pigeons:** 9 into 8 in 0.9 seconds instead of 1.8 and 10 into 9 in 7.0 instead of 19, and both are in the yardstick now (`examples/yardstick`), where `reduce` is a switch that carries something: without it they take 5.0 seconds and more than 20.
- **The yardstick otherwise:** no instance takes more than one and a half times what it took. The run had three that seemed to, measured while something else used the machine; alone they take what they took, but for `branch` with 8 bytes as RISC-R, 0.90 seconds against 0.73.
- **Not a gain everywhere:** the satisfiable formula of `factor` with 2 bytes takes the loop 2.1 to 2.2 seconds now and took 1.2 before; kissat and cadical take 0.5 and 0.6, the median of five seeds. With one run of the loop that may be luck again, and there is no way yet to tell: the loop has no seed.
- **`make others` with seeds:** on the formula of `factor` with 3 bytes the median of five seeds is no answer in 20 seconds for kissat and for cadical, as for the loop.

## The baseline, and what a word that is not known costs

`fork` and `loop` are switches now, and with them off, and `fold`, `hash`, and `cancel` off, bitr is its own baseline: it unrolls the model on one path, makes gates of every operator, and counts by truth tables over the inputs (`make example`).

- **How far the baseline gets.** On the running example, 851 and-gates and 1,027 rows. On rotor's model of the division example with 4KB of memory, 19,632 and-gates after one step, 347,429 after two, 957,364 after three, 3 million after five, 12.8 seconds, and no answer for ten steps in a minute. The bad state is at step 77.
- **Unrolling alone, with everything else on** (`-no fork`), is as good as forking while the program counter is known: the division by zero, which comes before any branch on the input, is found in the same 0.07 seconds, with the same 80 and-gates. On the five other examples tried, which branch on the input first, there is no answer in a minute, or no memory left.
- **What steers it: a count, made on `simple-if-else` without `fork`.** Predicted before: no gates while every word that decides the shape, the program counter and the addresses, has one known value; from the first step at which one has not, gates in proportion to the size of memory, and not to the two values the program counter really has. Measured, with 4KB, 16KB, and 64KB of heap and stack:
  - Steps 1 to 72 build no gate. Step 73 reads the input: 31 gates, and 379 more up to step 84, all data. Step 85 is the first with a program counter that is not known, the step at which bitr with `fork` forks into two paths. From there every step builds thousands of gates, and from step 95 on 362,000, 601,000, 839,000, 1,075,000, 1,311,000: a quarter of a million more with every step.
  - **The second half of the prediction was wrong.** The size of memory makes no difference: 1,311,095 gates in step 99 with 4KB and 1,336,983 with 64KB. A read at an address that is not known is not a choice over the segment but over the cells written so far, and these grow with the steps, not with the memory.
  - **What the gates are in proportion to is the reads.** In steps 95 to 99 the gates built per read that is resolved are 193.5, 196.3, 195.1, 194.3, 193.7. A choice between two words of 64 bits is 192 and-gates. So on this run the cost is one choice of a word per cell that an access may mean, as far as the checker knows, and nothing else: about 195 gates times the number of such cells, summed over the accesses of a step; zero where every address has one known value, which is every step with `fork`.
  - One program, and the proportion holds over five steps before the run is stopped. It is the first number that says what a decision not to split costs before it is taken: the cells that the accesses of the next step may mean.

## An invariant is slack taken away

Predicted: if the backward checker is told what the translation knows about a word of history, the rows of the table above that take 12 to 45 seconds take a tenth of a second. Run on the parked checker, with one addition made there and not in the repository: of an unknown word, only some bits are unknown, and the others are what they are. The 5th and the 6th word from the top of the history, the two stack addresses, seconds on `simple-assignment` and on `nested-if-else`:

| what is known of the word | unknown bits | the 5th | the 6th |
| --- | --- | --- | --- |
| nothing | 64 | 11.2, none in 60 | 33.9, 42.5 |
| it is below 4GB | 32 | 15.4 | |
| it is in the 64KB of the stack segment | 16 | 0.17, 0.17 | , 1.13 |
| and a multiple of 8 | 13 | 0.13, 0.13 | 1.00, 1.14 |
| and within 256 bytes | 5 | 0.11 | 0.12 |
| all of it | 0 | 0.10 | 0.10 |

- **Confirmed.** That the word is an address in the stack segment takes 84 times off the one row and 34 times off the other, and makes the row that had no answer in a minute one of 0.13 seconds. And-gates go with it: 26,734 instead of 1,358,178 for the 5th word.
- **The step is between 16 and 32 unknown bits,** which is between knowing the segment and not knowing it. With the segment known, an access through the word may mean the cells written in the stack, which are few; without, the cells of every segment, the history in the heap among them. That is the count of the section before: the cells an access may mean.
- **So an invariant, here, is slack taken away from a word that decides the shape:** 48 of its 64 unknown bits, none of which was entropy, since the word has one value. What it buys does not depend on how many bits it takes away but on which.

## What a program erases

Predicted: of the instructions a program executes, well over half are bijective and affine, and most of what the others erase is of no consequence. Counted on the traces of selfie's emulator (`-d`), by a script that is not in the repository: an instruction is *bijective in place* if it is `x += c`, `x += y`, or `x -= y` on a register; *erasing* if it overwrites a register or a word of memory; and a word *comes from what was read* if it was computed from the bytes of a `read`, by way of registers, memory, and addresses. On the 18 symbolic examples with the input `1`, five of the families, and the first 3 million instructions of selfie compiling one of the examples:

| | bijective in place | erasing | control | of the erasing: the old value comes from what was read |
| --- | --- | --- | --- | --- |
| the 18 examples | 13% to 27% | 62% to 73% | 4% to 12% | 0% to 33%, 11% in the middle |
| `branch`, `sum`, `password`, `factor` | 18% to 21% | 65% to 69% | 8% to 11% | 3% to 11% |
| `loop` with 64 iterations | 10% | 81% | 10% | 24% |
| selfie compiling | 24% | 67% | 9% | 1.3% |

- **The first half is wrong.** A fifth of the executed instructions is bijective in place, not well over half. Two thirds overwrite: selfie's code loads, computes into a temporary, and stores. A bijective core in the sense of the instructions is small in this code.
- **The second half holds.** Of what is overwritten, nine tenths in the middle, and 98.7% in the real run, does not depend on what was read: it is the same in all worlds that take this way, and erasing it erases nothing that a checker of all inputs has to keep. What is left, the overwrites of words that come from what was read, the branches on such words, and the reads, is 10 of the 109 instructions of `simple-if-else`, and 1% of the 3 million of selfie.
- **So the boundary is narrow, and it is not where the instructions say it is.** By instructions, two thirds of a run is irreversible; by entropy, a hundredth to a fifth. The translation to RISC-R keeps history for the two thirds, which is the slack that the bit-length loop showed as 768 bits kept for 1 bit destroyed.
- **What this does not say:** a word that comes from what was read may still be determined by the rest, so the fifth is an upper bound; and the count is of one input a program, on one way through it.

## Can the invariant be had from the model?

Predicted: the fact that helped, that an unknown word is an address in the stack segment, can be had from the model, in which an access outside every segment is a bad state; with "no bad state so far" the gain would be the same 30 to 80 times. Tried on the parked checker by taking each segment for the word in turn, which is what a split on the segment would do:

| the word is taken to be | the 5th, two examples | the 6th |
| --- | --- | --- |
| in the stack segment | 0.28, 0.18 | 1.13, 1.27 |
| below 4MB, which is code, data, and heap | 16.3, 114 | 24.2, 27.1 |
| nothing known, as before | 11.2, none in 60 | 33.9, 42.5 |

- **Wrong.** The model says that the address is in some segment, not in which, and showing that it is not in the heap costs what the whole search cost: the heap holds the history, and every cell of it is a cell the access may mean. A split on the segment gains nothing; the gain of the section before was in knowing the stack, which the translation knows and the model does not say.
- **What a reversible model does give here is that the wrong half need not be shown wrong.** The state the checker starts from has one past, since the step is a bijection: once the stack is tried and leads back to the initial state, in 0.2 to 1.3 seconds, there is no other history to look for. That is Theorem 3 as a bracket, at most one world, and it turns the question into which half to try first, which is the estimate's. Not built.

## History only where something is erased?

Proposed: let the translation keep history only where the overwritten value depends on what was read, which is a hundredth to a fifth of the overwrites. **That does not follow.** To run backward, the machine has to restore the old value, and for that it has to be recomputable, not merely the same in all worlds: a value that does not depend on the input is known to a checker that runs forward, and to nobody who comes from the end. What the translation can leave out is what it knows itself. Counted on traces, several inputs a program: of the overwritten values, how many are zero, so that the overwrite is an addition, or the same whenever the instruction at that address is executed, so that the translation could know them:

| | zero | the same at its address | either |
| --- | --- | --- | --- |
| the examples without a loop or a recursion | 35% to 39% | 89% to 100% | 92% to 100% |
| with loops | 12% to 26% | 54% to 76% | 55% to 77% |
| with recursion | 10% to 34% | 21% to 41% | 29% to 50% |
| `branch`, `sum`, `factor`, `loop` | 0% to 30% | 47% to 60% | 47% to 69% |
| selfie compiling, the first million instructions | 8% | 18% | 24% |

- In a program that runs straight through, nearly every overwritten value is one the translation could know. In a real run it is a quarter: history would shrink by a third, not by 4 to 50 times.
- The rest is values that change from one execution to the next without depending on the input, counters and temporaries. They are recomputable, which is what the compound assignments and the loops without history of `riscr.md` are for, at the price of computing twice. How much of a real run they cover was not counted.

## What keeps paths from being joined

Two predictions, about what the compiler and a reversible program know that the checker does not.

**Dead registers.** Predicted: where `join` refuses two paths at the same program counter, the register that differs is nearly always one that nobody reads again. Counted with a copy of bitr that says at which program counter and for which register it refuses, and traces of selfie's emulator on several inputs that say whether that register is written before it is read from there on:

| | refused for | of the refusals, the register is dead |
| --- | --- | --- |
| `branch` with 8 bytes, as RISC-U | `t0`, `t1` | 56 of 56, with `wait` 28 of 28 |
| the examples without recursion | `t0`, `t1`, `t2` | 12 of 12 up to 46 of 60; none below 72% |
| the examples with recursion | `ra`, `sp` | 0% to 17%, but for one |

- **Right where there is no recursion:** what keeps paths apart there is temporaries that are dead, and the compiler knows that they are.
- **Wrong where there is:** paths in different calls differ in the return address and the stack pointer, which are read again. These paths are different, and nothing a compiler knows makes them one. They are also where most refusals are: millions with `wait`, which is a cost of its own.

**Clean temporaries.** Predicted: `branch` written with compound assignments, `c += 1` and `i += 1`, which riscr compiles without history, is joined as RISC-R with `wait` as it is as RISC-U. As RISC-R, with 12 bytes:

| | forks | paths at most | seconds |
| --- | --- | --- | --- |
| as it is | 78 | 15 | 1.9 |
| as it is, with `wait` | 78 | 24 | 3.0 |
| with compound assignments | 78 | 14 | 1.7 |
| with compound assignments, with `wait` | 13 | 2 | 0.28 |

- **Right,** and to the number: 13 forks, as RISC-U has. It is the first measurement in which reversible code is of use to the checker, ten times here.
- **And the reason that the translation as it is does not join is counted now:** of 17,901 refusals as RISC-R with `wait`, 14,185 are for `s2`, the history pointer, which was a guess before. Paths that have taken different numbers of branches have pushed different numbers of words. Code without history has no such register.

## What is known already

Read on December 1, from the papers themselves: eleven were fetched and read in full or in the sections that matter, by readers with lists of questions. Not obtained: the paper of 2025 on reversing programs for error reachability and its thesis, the paper of 2023 from Munich on reversible computing for verification, veritesting, and the work on probabilistic symbolic execution, which are known here from search results only.

- **Dropping a path that differs from one seen only in what is never read again:** RWset (Boonstoppel, Cadar, Engler, TACAS 2008). A state is compared with cached ones at the same program counter and call stack after intersecting with what is read from there on, which is found by exploring, not by a static analysis; on a hit the path ends. It prunes and does not join. Its own related work has the idea from explicit-state model checkers. Ibing (2014) does it with a crude static liveness at function exits: twice as fast overall, and slower where nothing can be dropped.
- **Joining paths that differ in what is read again, and when:** Kuznetsov, Kinder, Bucur, Candea (PLDI 2012). Per location and variable they estimate the questions to the solver that would be added after the location if the variable were symbolic, by a descent over the control flow graph with a probability for each branch and a bound for each loop. A variable is *hot* where that is more than a share of all questions to come. Two states at one location are joined if every hot variable has the same concrete value in both or is symbolic in one already; values that differ become choices, and the path conditions a disjunction. They say that RWset is the special case in which nothing is joined unless what differs is never used again. bitr's `join` is this with every register hot and no word of memory hot.
- **Which state goes next, so that states meet:** the same paper. States that are like a recent predecessor of another state, within 8 basic blocks, go first, and the search strategy is taken over only for that. This is `wait`, with its 64 instructions. Joined dynamically, 69% of the states sent ahead are joined, and it is 15% slower than joining statically where everything is explored, with better coverage.
- **That it can lose:** on 14 of the 96 core utilities their tool explored fewer paths; slow questions "commonly contained ite expressions and disjunctive path conditions"; an index that was concrete is symbolic after a join and needs the theory of arrays. The survey of Baldoni and others has the problem of memory as this notebook met it: "a symbolic address may reference any cell in memory, leading to an intractable explosion", and the ways around it, forking, a choice per possible cell, concretizing, or keeping reads symbolic only over a small range.
- **One loop with a boundary:** their words are that "all analyses lie along a spectrum, with search-based symbolic execution (no state merging) at one extreme and whole-program verification condition generation (static state merging) at the other". As future work they name their estimate as a way to partition the conditions of bounded model checking.
- **A word that is a choice between values, the program counter included:** MultiSE (Sen, Necula, Gong, Choi, 2014). A value summary is a set of guarded expressions whose guards are disjoint and cover everything; operations go through all pairs, a load and a store through all addresses, equal values are put together, and the guards are decision diagrams, without which it ran out of memory on quicksort. The `choose` that was taken out is this with constants only and a limit. MultiSE never forks. It reports 1.3 to 87 times over plain execution, least where the summaries are largest.
- **Reversing:** Chatterjee and others (2021) reverse a transition system by exchanging the variables before and after in every transition, to compute invariants backward in one step; an update that is injective is not treated differently, and what going backward costs is not discussed. Lanese and Vidal's semantics of Janus keeps no history, since a history "is not strictly necessary when the considered language is reversible", and going backward the assertion at the end of a conditional says which side was taken. Neither says anything about analysing programs.
- **Reversible circuits:** equivalence of two is checked by putting one behind the inverse of the other and asking whether the result is the identity (Amarú and others, 2016), 12 times faster, which they put down to exclusive ors and a smaller formula. That an ancilla is clean again is checked by a formula per wire and two questions, of which one is that the other wires do not depend on it (Su and others, 2025); a program that uncomputes safely is one that is equivalent to a deterministic one. None of the three says that code that uncomputes is easier for an analysis of programs.

**What that leaves.** `join`, `wait`, `choose`, dead registers, the boundary, and the trouble with addresses are all in print, with a criterion finer than ours and a hundred programs behind it; what this notebook measured about them are their trade-offs, found again. Not in any of the eleven: that a program written without history is joined where its translation with history is not; erasure, entropy, or injectivity as a criterion for joining; and counts of inputs over joined paths held to a ledger (their count of paths over-estimates after a join, and they say so). The first of these is explained by their criterion, the history pointer is a hot variable that differs, so it is an observation and not a principle.

## What is known about counting

Read on December 1 and 2, ten more papers from the texts themselves. Not obtained, and known from search results only: the first paper on probabilistic symbolic execution (Geldenhuys, Dwyer, Visser, 2012) and the first that put a projected counter behind a bounded model checker (Klebanov, Manthey, Muise, 2013).

- **Counting the inputs of each path and adding them up, with the paths that are not explored to the end as a class of their own, is established.** Phan's thesis (2015) has it from Filieri and others (2013): a path is labelled as reaching the property, as violating it, or as grey, "because the path is not fully explored", and the reliability is the first count over the sum of the three. That is bad, halted, and open. Path conditions "are mutually exclusive" is a proposition there. Loops are bounded.
- **Counting on the formula of a bounded model checker, projected, is the standard way,** and what the tools since do: the C bounded model checker and a counter with projection, exact or approximate, for the reliability of programs as "the ratio of failing runs to total runs" (counterSharp, as others describe it), for machine-learned models, and for how much an attacker controls. A tool of 2026 for bit-vector formulas bit-blasts and hands over to an exact and to an approximate counter, with all simplifications of words turned off so that the count is kept, and finds that better than counting on words, 640 instances against 111. None of them has arrays or memory. Exact counting is reported at small sizes: 2^16 models in the thesis, 16 features of a model, a few of 251 instances out of time in five minutes.
- **Our family `branch` is a case that was solved in 2014 without paths.** Fremont and Seshia count each branch condition once over the bits it depends on, where the conditions depend on disjoint bits, and a path's count is the product, with a factor of two for every bit that no condition touches, which is the scaling of `count_formula`. They report the distribution over 2^624 paths in 54 minutes.
- **A count that is held to something is known, and stronger than a ledger.** A count of a formula is certified by a proof that the formula is equivalent to a graph in which every sum is of parts with disjoint models, shown part by part, and every product of parts over disjoint variables; the checker and the evaluation are verified in a proof assistant (Bryant, Nawrocki, Avigad, Heule, 2025). It costs 12.5 times the time of counting in the middle. Another system has rules after the algorithms of counters, which is what `tests/bitr-trace.c` is. Neither checks, run by run, that what was disposed of sums to all 2^n, and neither projects. A paper of 2026 on how often a program fails keeps a tree of regions of the input, closes a region when all its inputs go one way, and reports an interval as wide as the regions left open, with "leaf masses sum to one" as an invariant by construction; it samples, on small integer programs, and does not count.
- **The models of this repository have been checked before, without counting.** Bolotina, Pleschinger, Kirsch, and Muroya Lei (2025) check rotor's models of the same kind of programs with decision diagrams that map the values of the input to the value of each word of state, which they call domain propagation; the program counter stays symbolic and nothing forks. It decides whether a bad state is reached and "can output all the found inputs". A diagram of that kind has the count for the asking; the paper does not ask.
- **Entropy is in this literature as what is measured,** the leak of a program in bits as the logarithm of a count, and nowhere as what steers a count. Reversibility is in none of the ten.

**What that leaves.** Counting inputs that reach a bad state, path by path, with what is not explored kept apart, is prior work since 2009 to 2013, and on one formula since 2013. Not found as one thing: such a count on machine code with memory, with paths joined, exact, and checked on every run to account for all inputs. Each part is known; the ledger is the cheapest of the known ways to hold a count to something, and the weakest. What an honest comparison is: the same programs through the C bounded model checker and an exact counter with projection onto the input.

## The map: three numbers for every switch

`make map`, 10 instances (the running example, pigeons into holes asked whether and how many, three families, and three symbolic examples as RISC-U) with every switch turned around, 20 seconds each, 8 minutes. No switch changes an answer. Predicted: at least fifteen of the seventeen switches win on one of regions, work, and kept and lose on another; fewer than ten, and the numbers are the wrong ones.

**Eight do.** A factor is what the number becomes with the switch against without, at the instance where it is most:

| switch | wins | costs |
| --- | --- | --- |
| `propagate` | regions by 210, work by 3,800 | kept by 7, since there is something to learn from |
| `learn` | regions by 50 | kept by 21 |
| `reduce` | work by 7.7 and kept by 5.8, on 9 pigeons | regions by 1.4 on 7 |
| `loop` | regions by 26 and work by 21 against the truth table | kept by 3.4 |
| `fork` | an answer on every model that branches on its input | regions by 2.8 and work by 1.6 where nothing branches |
| `wait` | regions by 3.3 on `branch` | work by 3.4 on a recursion, kept by 4.1 |
| `jump` | regions by 1.9 on 9 pigeons | regions by 2 on `sum` |
| `pure` | regions by 1.1 | work by 22 |

**Five only win:** `fold` (regions by 22, work by 120, kept by 12, and six of ten instances have no answer without it), `hash` (4.1, 1.7, 2.9), `cancel` (work by 3.4), `join` (9.4, 3.1, 11, on `branch`), `watch` (work by 6.5 to 490). **Four only cost:** `ask` (regions by 4.7, work by 5.4), `branch`, `phase`, `restart`.

- **So the prediction fails, at eight of seventeen.** Two reasons, and they are not the same. The five that only win have a price that the three numbers do not count: what the rule itself takes, the look into the table of `hash`, the lists of `watch`, the comparisons of `join`, which were millions on the recursive examples. Work counts what is built and looked at, not what deciding takes. The four that only cost have no instance in the map on which they win.
- **`branch` loses, and badly:** without it, 9 pigeons into 8 holes take a tenth of the regions and a thirtieth of the work, and no instance gains from it by more than a tenth. That was seen once before, on `factor`, and put down to luck. `restart` and `phase` lose on pigeons as well, by 2 to 3.5.
- **`propagate` did nothing,** in the map as in the yardstick: with `watch` on, the loop propagated whatever the switch said. Turning `propagate` off turns `watch` off now, and the row above is from after that.
- **What would make the three numbers enough is not known.** One candidate is the selfie way: work as the instructions that bitr itself executes on mipster and kept as the memory it allocates there, which count everything and are exact, at the price of small instances.

## Is work time? The map on mipster

Mipster counts every instruction that bitr executes, so it says what the three numbers miss. The map again, on mipster, on what is small enough for it (the example, 7 pigeons asked whether and how many, `branch` and `sum` with 2 bytes, the division by zero, the fibonacci), with every switch turned around, 126 runs. Predicted: at least three of the five switches that only win (`fold`, `hash`, `cancel`, `join`, `watch`) cost instructions somewhere; and instructions per unit of work stay within a factor of 2 for the switches of the loop and leave it by more than 5 for `fold`, `hash`, or `join` on models of binaries.

- **The first run did not finish, and that was the result.** On a formula a unit of work was 800 instructions whatever the switch. On a model of a binary it was 100,000 and more: `branch` with one byte took 6 units of work and 1.0 billion instructions. Not by the overhead of a rule, as predicted, but by two things work did not count at all: reading the model (155M instructions for 108KB), and a path taking a step, which went through all nids of the model several times to find its next and bad lines, 6.1M instructions a step.
- **The scan was a defect, and is gone.** `link_nids` gives the next nid that has a line; a step is 1.4M instructions now. A profile by function found it in a minute; the three numbers had hidden it for as long as they were there.
- **Work counts reading and evaluating now:** a character read and a bit of a line of the model evaluated, each as one. With that, over the 116 runs with an answer, a unit of work is 236 to 1,618 instructions, 790 at the median. Outside a factor of 2 of the median are only the rows of a truth table (a gate computed for a row is a third of a unit), counting without `propagate` or `watch`, and the running example, which is small enough for the startup of bitr to show.
- **Both predictions fail.** None of the five that only win costs instructions on any instance: they only win here, and what their rules take is too little to see. And the ratio did not leave the band by the overhead of a rule but by work that was not counted. Per switch, instructions and work agree on where the least and the most is, for all seventeen.
- **Kept is in words now,** and mipster does not help with it: a run accesses 5 to 11MB whatever it does, since tables are allocated ahead.
- **The gcc build and the selfie build disagreed** on the work of the running example, 803 against 809: gcc and selfie evaluate the arguments of a call in different orders, so `aig_or(aig_and(..), aig_and(..))` numbered the gates differently. The measure is a property of the run now and `make measure` checks it.

## A partial proof, and two experiments on it

A working definition, with no encoding in it, as it was before `bitr.md` took it up; there a partial proof is now a proof by the three rules of counting with goals, of which the partition here is the case of the sum rule alone. W is the set of worlds, a question is a set B of them, and its answer is |B|.

- **A claim** is a region R, a set Q, and bounds: lo <= |R and Q| <= hi. With time, Q is a set of states and the claim is about the states of the worlds of R after t steps.
- **A partial proof** is a finite set of claims about B whose regions partition W. It says that |B| is between the sum of lo and the sum of hi. It is sound if every claim is true, its open part is the sum of hi - lo, and it is a proof if that is zero: a refutation if every hi is 0, a witness if some lo is 1 or more, a count in general. Every question has the trivial one, W with the bounds 0 and 2^n.
- **Refining** a partial proof splits regions and does not widen bounds; by Theorem 1 the open part does not grow. **Coarsening** is the same backwards: regions merged into one that is easier to describe, with their bounds added. The open part stays the same; what is lost is where in the region the worlds were settled, which is work, and that the bound can be checked without doing that work again.
- **A claim is justified** if the bracket decides it without splitting, and a witness, which is a region of one world, by running it in the reference. A claim that is not justified is guessed. A false claim on R is fixed by the bounds 0 and |R|.
- **A lemma** is the claim that the set of worlds that violate it is empty. A wrong lemma is a region with an open part of its own.
- **A relation** is a second form of claim: two regions have the same count, by a bijection between them. A symmetry of a formula is one, and the step of a reversible model is another, which is Theorem 3.

The loop refines the trivial partial proof until nothing is open, the ledger checks that the regions partition W, and advice is a partial proof from outside. BTOR2 lines, the trace, and cubes in DIMACS are encodings of it. Not in the definition yet: how a region that is not a cube is described.

**A lemma as a `constraint`, checked by the ledger of paths.** Predicted: a lemma that is true takes no world out, and one that is false takes out exactly the worlds that violate it, and the ledger says so. On rotor's model of `sum` with 2 bytes, 65,536 worlds, 4 of them bad:

| lemma appended as a constraint | bad | halted | constrained | all |
| --- | --- | --- | --- | --- |
| none | 4 | 65,532 | 0 | 65,536 |
| the program counter is aligned (true) | 4 | 65,532 | 0 | 65,536 |
| the first byte is not zero (false) | 3 | 65,277 | 256 | 65,536 |

- **It holds.** The false lemma loses one of the four bad worlds, and the ledger shows the 256 worlds in which it was lost. Without `-ledger` the count is 3 and nothing says that it should be 4.
- **The check is not free:** 20.2M work with the ledger against 0.47M without, a factor of 40, which is the count of the worlds that reach no bad state.
- **Neither lemma changes work forward,** as expected: from a known initial state there is nothing for a lemma to tell.
- **The reference was wrong, and a wrong lemma on the running example showed it.** "At 3, the sum is at least x" is violated in the state in which 167 is bad. The model checker entered that world as constrained, the reference counted it as bad: it took the first property by nid, and the bad came first. A state that violates a constraint is not a state of the model, so the reference looks at constraints first now, and `make example` has both lemmas.

**Do siblings want the same setting?** A formula as 16 cubes over its first four variables, each cube under six settings of the loop (by default, and without `branch`, `phase`, `restart`, `jump`, `reduce`). Predicted: the setting that is best on the first cubes is best on over 90% of the rest for pigeons, and no better than chance for `factor`.

- **9 pigeons into 8 holes: all of them.** Without `branch` is the best setting on all 16 cubes, by 1.2 on the easiest (5,674 work) to 19 on the hardest (12.5M). A setting chosen on any one cube is the best on every other. All cubes together take 2.1M work without `branch` against 23.5M by default and 25.4M for the formula whole.
- **`factor` cannot be judged.** Its first variables split it into cubes that the bracket alone refutes, 14 of 16 and 126 of 128, and one cube per solution. The two cubes left both want no `branch`, by 2.1 and 3.1. Two is not a sample.
- **So the experiment says less than it seems.** On pigeons the siblings agree because one default is wrong for the whole formula, not because the best setting differs between formulas and the siblings know. And a partition over the first variables is not a partition into alike parts: for it to carry evidence, the split has to be where the loop would split.

## Does a partial proof that is handed back save the work that made it?

Three counts on what is there, with clauses and constraints written by hand. Nothing was predicted with a number; what was expected is that checking is cheap and that decided regions are not done again.

**Checking is not cheap.** A run on a formula with its trace, and `bitr-trace` replaying it:

| formula | the run | the replay |
| --- | --- | --- |
| 9 pigeons into 8 holes | 0.03 s | 0.37 s |
| 10 pigeons into 9 holes | 0.18 s | 5.0 s |
| `factor` with 2 bytes, the hard one, 2,628 variables | 1.4 s | no answer in 10 minutes |

The checker propagates by looking at all clauses, as the loop did before `watch`. It was written to be simple and trusted on formulas of a hundred variables, and it is. For checking to be the cheap operation, it needs watched literals, or the proof needs to say which clauses a step uses.

**Decided regions as clauses, on a formula.** 9 pigeons into 8 holes as 16 cubes over four variables; a cube that is refuted comes back as the clause that forbids it. The whole formula takes 783,511 work, and the 16 cubes apart 2,132,231: the split itself costs 2.7.

| cubes handed back, hardest first | their work | work of the formula with their clauses | work of the cubes left, apart |
| --- | --- | --- | --- |
| 0 | 0 | 783,486 | 2,132,231 |
| 1 | 644,121 | 825,931 | 1,488,110 |
| 4 | 1,532,255 | 666,237 | 599,976 |
| 8 | 1,956,476 | 136,478 | 175,755 |
| 12 | 2,095,333 | 26,483 | 36,898 |
| 15 | 2,127,381 | 5,603 | 4,850 |

- **With most of the cubes handed back, the work left is that of the cubes left,** within a third.
- **One cube handed back saves nothing,** even the hardest: a clause of four literals says something only where three of them are false, and the loop does not split there.

**Decided regions as constraints, on a model.** `branch` with 8 bytes, where every byte below 128 is a branch and the bad worlds are those with all bytes below 128. A byte handed back as "decided above 128" is the constraint that it is below.

| bytes handed back | work, without `join` | paths | work, with `join` |
| --- | --- | --- | --- |
| 0 | 38,240,489 | 256 | 3,915,179 |
| 1 | 19,870,717 | 128 | 3,388,342 |
| 2 | 10,703,357 | 64 | 2,963,467 |
| 4 | 3,320,202 | 16 | 2,063,578 |
| 8 | 1,224,265 | 1 | 1,224,265 |

- **Without `join` every byte halves the work,** as it halves the paths: a fork into a region that is decided is not taken.
- **There is a floor,** 1.2M: the one path left is read and evaluated again from the first step. A partial proof has guards and no states, so the way to what is open is not saved. With `join`, which shares that way already, handing back saves a factor of 3 and not of 30.
- **So: yes for what is decided, no for the way there, and checking has to become cheap first.**

## Two things about `watch` and `jump`

Moved here from `bitr.md`. In a loop that goes back one region at a time, a clause that was learned in one half of a region may imply a literal in the other half, or violate it, without any of its literals having become false since; so every region looks once, as a whole, at the clauses that are new to it (`examine`), and only then at watched clauses. A jump must end in a region: if the level a learned clause asks for lies inside the suppositions that the first bracket made, by pure literals, there is no region to go back to, and the loop begins again instead. The first version gave up the second half of the region of all worlds there and said unsatisfiable; the checker of traces refused the trace.

## Do the questions fall into independent parts?

The product rule says that a question whose parts share no bit is counted part by part. Bitr uses it only for the bits a question does not reach. Is there more to have? A count on the code that is there: for every question the model checker asks, the conjuncts at the top of its circuit, and the parts into which they fall when two conjuncts that share an input are one part. Predicted: fewer than 10% of the questions on the symbolic examples fall into parts, and most on `branch`.

| models | questions | in parts | with two parts of more than one bit |
| --- | --- | --- | --- |
| the 18 symbolic examples | 599 | 4 | 0 |
| `branch` with 8 and 12 bytes, with and without `join` | 8,932 | 8,924 | 0 |
| `password` with 8 bytes | 34 | 32 | 30 |
| `sum` with 8 and 16 bytes, `loop`, `factor` | 18 | 0 | 0 |

- **The prediction holds, and says less than it seems.** On the symbolic examples under 1% of the questions fall into parts. On `branch` nearly all do, but every part is one bit: a byte is below 128 by its top bit alone, and a conjunct that is one bit is what unit propagation settles without a split.
- **`password` has parts of more than a bit,** up to 8 of them, a byte each. Bitr counts it with 64 decisions and no conflict over 17 questions: a byte that is compared with a constant is settled by propagation as well.
- **`sum` and `factor` are one part,** as they must be: every byte goes into one sum, or one product.
- **So on what bitr is measured on, the product has nothing to win,** beyond the bits a question does not reach. It would on a question with two parts that each need search, such as two sums over different bytes. No such model is on the yardstick, and writing one to make a rule win is not a reason to build it. The product stays a rule in `bitr.md` and is not built.

## Checking made cheap: a learned clause names what it follows from

Checking is the trusted operation and took ten times longer than the run, and more. Predicted for watched literals in the checker: under twice the run on the three formulas. Built first, since it is simpler, lists of where a literal occurs: `factor` came back, in 55 seconds, and the pigeons got slower, 0.87 and 22.9 seconds. A profile says why: all of it is looking at clauses, since every literal that becomes false visits every clause it occurs in, and learned clauses are long.

So the checker does not look at all. The loop knows which clauses it resolved a learned clause from, the conflict and the reasons of the literals it replaced, and writes them into the trace, the reasons first implied first and the conflict last. With the literals of the learned clause false, each of them in that order implies a literal and the last is violated: the checker follows them and looks for nothing. What clauses imply with nothing supposed stays while it does, since the loop leaves those literals out of what it learns.

| formula | the run, with its trace | replay before | replay by lists of occurrences | replay by the clauses named |
| --- | --- | --- | --- | --- |
| 9 pigeons into 8 holes | 0.04 s | 0.37 s | 0.87 s | 0.013 s |
| 10 pigeons into 9 holes | 0.19 s | 5.0 s | 22.9 s | 0.034 s |
| `factor` with 2 bytes, 2,628 variables | 1.5 s | none in 10 minutes | 55 s | 0.54 s |

- **The replay takes a third of the run and less,** where the prediction asked for twice. All 11,794 learned clauses of the three follow from the clauses named, at the first attempt.
- **The checker got simpler, not more complex:** no watched literals and no lists, one procedure that looks at one clause. A learned clause that names nothing is still checked the slow way, by looking at all clauses.
- **It is what the theory says a justified claim is:** one that names what justifies it. Looking for the justification is search, and belongs to the loop.

## The goals of a run that stops

With `-goals`, a run that stops at a bound prints each path at the bound as a goal: the number of its worlds, if it counts, the value of the first state that forked, which is the program counter, and one of its worlds. Predicted: on a symbolic example stopped at a bound that paths reach, the goals are at most 16, their worlds are as many as the ledger of paths has open, and each world printed is at the bound for the reference.

- **It holds on the one tried.** The three-level nested loop after 300 instructions: 6 goals of one world each, the inputs 49 to 54, at six program counters; the ledger has 250 halted and 6 open; the reference, given each of the six, says 0 to 1 of 1, and 0 of 1 for 55. The witness that the run without a bound finds is 49, the world of the first goal.
- **A goal is not said by its guard,** which is a circuit over input bits and no line of the model, but by a world that is in it. A world is the smallest thing that can be handed on and run, by the reference or the simulator with `-i`. What the report does not say is which worlds are *not* in a goal, other than by their number.
- **What it costs:** a question per goal, for its world. On the example, 8.53M work against 8.37M.

## Two machines that do not exist

Moved here from `bitr.md`. A machine whose run can be set at its end as well as at its beginning (postselection) would have the exact bracket: n splits. A quantum computer holds all worlds and reads out one at random; Grover's search finds one of N marked worlds among 2^n in about the square root of 2^n / N runs forward and backward, which a reversible model allows as it is. Counting with postselection is exactly as hard as counting (Aaronson 2005). A solver simulates setting the end, and its search is what that costs on a machine that cannot.

## Who reads a partial proof: a second run, another checker, a person

All three, was the answer. Two counts on what is there, with lines written by hand, on the three-level nested loop (256 worlds, 1 bad, found after 394 instructions; stopped after 300 it has 250 halted and 6 goals).

**A second run with a larger bound, on the goals only.** The goals are the inputs 49 to 54, so the 250 decided worlds are handed back as the constraint that the input is one of these.

| run | work |
| --- | --- |
| to 300 | 8,364,089 |
| to 5,001, whole | 9,567,889 |
| to 5,001, the goals only | 8,278,184 |
| the same with the ledger of paths | 27,077,851 |

- **The answer is right:** 1 bad, 5 halted, 250 constrained.
- **It does not pay.** The second run saves 13% of a whole run, and with the first it is 1.7 runs. The 250 worlds that were decided were the cheap ones, and the way to the goals is evaluated again. Whoever wants a larger bound should ask for it at once. What is handed back pays where what was decided was dear, as on `branch` without `join`, and not here.

**A lemma, checked as a bad state and not by counting.** The ledger of paths says how many worlds a lemma takes out, and that is a count of the worlds that reach no bad state. Whether it takes out any is a question of the kind the model checker asks anyway: the lemma's negation as a `bad`.

| lemma | written as | count | work |
| --- | --- | --- | --- |
| none | | 1 | 9,567,889 |
| the program counter is aligned (true) | `bad` of its negation | 1 | 9,577,341 |
| the same | `constraint` | 1 | 9,577,332 |
| the same | `constraint`, with the ledger | 1, 0 constrained | 10,192,575 |
| the first byte is not 50 (false) | `bad` of its negation | 2 | 69,492,156 |

- **A lemma that is true costs a thousandth more,** checked as a bad state or used as a constraint. With `-all`, the wrong one is refuted after 1 instruction by a world, the input 50, which is what whoever guessed it needs.
- **A lemma as a `bad` is also what another checker reads:** a BTOR2 file with one more property. So one file serves the person who guesses, bitr which checks to a bound, and a checker that proves for all bounds.
- **Regions are lines of the model here** because the open bits are bits of a state that never changes, the input buffer. Where that holds, any guard can be written as BTOR2 over that state, and a region needs no format of its own.

## A claim about the model: the summary of a loop body, checked from any state

What a partial proof says about the worlds of a question is used once. A claim about the step of the model, an invariant or a summary of a piece of code, holds for every bound and every question. Can bitr check one, and what would using it save? Bitr starts from the initial state only, so "from any state" is written as a program: the body of the loop of `sum`, with the sum so far read from the input, 8 bytes that may be anything, and bad if the sum after the body is not what the summary says.

| harness | claim | count of violations | questions | work, of which 110,000 are reading the model |
| --- | --- | --- | --- | --- |
| `s = s + byte`, against `s0 + byte` | true | 0 of 2^72 | 0 | 448,708 |
| `s = s + byte`, twice, against `s0 + 2 * byte` | true | 0 of 2^72 | 2, with 623 decisions | 716,986 |
| `s = s + byte`, against `s0 + byte + 1` | false | 2^72 of 2^72, with a world | 0 | 453,481 |

- **The check is cheap and needs no new mechanism.** A summary that is the code said again is the same circuit, and nothing is asked; one that is said differently takes a question; a wrong one comes back with a world. The 147 instructions of the harness are mostly the program around the body, which is 31.
- **Using it would save little here.** `sum` takes 31 instructions an iteration, about 70,000 work of evaluation. With 16 bytes that is 1.1M of 2.78M; the rest is the count of the sums that are 3, 8,547 decisions, which a summary of the body does not touch. So at most 1.6, and for it a step that takes a summary in place of 31 instructions, which is not there.
- **So for bitr going forward the direction is real as a check and not as a gain:** evaluating straight code is what it does cheaply already, and what it pays for are the questions.
- **What the harness can do that a run cannot** is the step of an induction: read any state that satisfies an invariant, run the body once, bad if the invariant does not hold after it. With a run to the head of the loop, that is a proof for all bounds, from a checker that only knows bounds. It is written by hand here.

## An invariant, by hand: a proof for all bounds from a checker that knows bounds

A loop that runs as often as its input says, up to 2^64 times, so that no bound decides it:

```
read(0, x, 8); n = *x; a = 0; i = 0;
while (i < n) { a = a + 2; i = i + 1; }
if (a != 2 * n) return 1; else return 0;
```

It is never bad. Stopped at a bound, bitr leaves nearly all worlds as goals:

| bound | at the bound, of 2^64 | work | time |
| --- | --- | --- | --- |
| 500 | all but 31 | 17.5M | 0.14 s |
| 2,000 | no answer in 5 minutes | | |
| 5,000 | all but 377 | 1,724M | 13 s |

The invariant `a == 2 * i` and `i <= n`, guessed from the source, and three programs written by hand, each with any state read from the input. Predicted: all three have no bad world, and together take less than the run to 5,000.

| check | what it is | bad worlds | work | time |
| --- | --- | --- | --- | --- |
| base | the program up to the loop, bad if the invariant does not hold there | 0 of 2^64 | 348,633 | 0.04 s |
| step | any `a`, `i`, `n` with the invariant and `i < n`; the body; bad if the invariant does not hold after | 0 of 2^192 | 1,729,009 | 0.10 s |
| exit | any `a`, `i`, `n` with the invariant and not `i < n`; what follows the loop | 0 of 2^192 | 1,151,299 | 0.10 s |

- **It closes.** Base, step, and exit together say that no world is bad, for every bound: 3.2M work, a 500th of the run to 5,000, which decides 377 of 2^64 worlds. This is information that no run to a bound has, and it is one line of invariant.
- **The step did not come back without `branch`.** Its half that says `i + 1 <= n` follows from `i < n`, a comparison and an increment of 64 bits, had no answer in 60 seconds with `branch` off and takes 0.075 seconds with it on. That is the instance on which `branch` wins, by 800 and more, three days after it was turned off for losing by 33 on 9 pigeons and by 4.5 on `factor`. So the best setting does differ between formulas, and by more than anything else measured here.
- **Open:** why the run to 2,000 has no answer where the run to 5,000 has one in 13 seconds.
- **What is by hand:** the three programs repeat the loop and what is around it, and that they are the loop of the program is not checked by anything. A mechanism would have to start the model itself at the head of the loop from any state that satisfies the invariant.

## Does every technique make the proof shorter?

No. The leaves of the proof on the running example, counted in a copy of bitr: a path step in which nothing is asked, a row of a truth table, an entry in a ledger of the loop.

| switches | counting the bad worlds | with the ledger of paths |
| --- | --- | --- |
| the baseline | 1,028 | 1,028 |
| `-no fork -no loop` | 259 | 515 |
| `-no loop` | 647 | 1,159 |
| all as they are | 126, by 14 splits | 905, by 146 splits |
| `-no fork` | 222, by 9 splits | 3,530, by 262 splits |
| `-no propagate` | 3,631 | 7,191 |

- **The baseline has four times the 256 leaves of running every world,** since every question is a table of its own.
- **`fork` makes the proof longer without the loop and shorter with it.**
- **The loop's proof has more leaves than there are worlds** when the worlds that reach no bad state are counted: its regions are over all gates, and every implied literal is a leaf. Counted in splits it is short.
- **So the size of a proof is two numbers,** splits and leaves, and neither falls with every technique. The sentence that was to be tested, every technique is a shorter proof of the same count, is false as it stood.

## `branch`, on or off, or both

`branch` loses by 33 on pigeons and wins by 800 on a comparison of words. Would the better of the two per formula pay? 537 formulas with `branch` off and on, 30 seconds each: the 407 questions that the model checker asks on five symbolic examples, the 34 of the induction by hand, 6 of pigeons, 5 of `factor`, and the 85 tests of cadical. Work on the 534 that one of the two answers:

| formulas | n | off | on | the better of the two |
| --- | --- | --- | --- | --- |
| of model checking | 407 | 171.5M | 171.3M | 171.3M |
| of the induction | 34 | 2.5M, and 2 without an answer | 4.3M | 3.9M |
| pigeons | 6 | 6.1M | 261.1M | 6.1M |
| `factor` | 4 | 20.9M | 93.1M | 20.9M |
| tests of cadical | 83 | 226.0M | 180.6M | 97.3M |
| all | 534 | 427.0M, and 2 without | 710.5M | 299.6M |

- **On the questions of model checking it makes no difference,** a thousandth. Forward from a known state the questions are easy either way.
- **The two differ by more than 2 on 15 of 534 formulas,** and `branch` is the better on 3 of them: the two steps of the induction that have no answer without it, and an adder of 128 bits from cadical's tests, 1.9M against 130M.
- **Racing the two does not pay.** Both at once is twice the better, 599M. One after the other with a budget that doubles, each attempt from the start, is 690M with off first and 781M with on first, since most formulas are harder than the first budget and are begun twice.
- **One order with one budget does:** `branch` on for the first 10M of work, then off, is 384M with every formula answered, less than off alone, which leaves two without an answer. With 1M it is 460M, with 50M 500M. The budget is a number chosen on 15 formulas, and that is all the evidence there is for it.
- **So far a decision is not due:** the lemmas that are checked to a bound ask questions of the first row.
- **Built, since the step of an induction is where it decides.** `branch` is on again, for the first 10M clauses that a question looks at (`BRANCH_WORK`); then a question that asks whether begins again, in order, with all learned clauses forgotten but the reasons of what is implied with nothing supposed. Only going on in order from where the search was, with what it had learned, did not do: 9 pigeons took 24.9M and 10 took 86.5M. Beginning again, they take 10.3M and 11.7M, and all 534 formulas together 338.3M with every one answered, against 427.0M and two without an answer for off, and 710.5M for on; predicted from the numbers above was 384M. A question that counts does not begin again and goes on in order.

## `-lemmas`: a constraint that is checked

With `-lemmas` the model checker asks, where it applies a constraint, whether a world of the path violates it, and prints the first. Predicted: a lemma that is true costs under 1.1 of the run on the running example, `sum` with 2 bytes, and the three-level loop, and a wrong one is reported with a world that violates it.

| model | lemma | work without | work with `-lemmas` |
| --- | --- | --- | --- |
| the running example | at 1, x is at least 128 | 2,473 | 2,559 |
| `sum`, 2 bytes | the program counter is aligned | 468,946 | 469,854 |
| the three-level loop | the program counter is aligned | 9,573,334 | 9,577,332 |

- **It holds:** 1.03, 1.002, and 1.0004. The wrong lemmas come back with a world: x = 255 for "at 3, the sum is at least x", and a first byte of 0 for "the first byte is not zero".
- **A run that stops at the first bad state had said that the lemma holds,** when it had not looked at the path on which it does not. It says now that it looked at the worlds before a bad state was found.

## What it takes to start from a state that is not the initial one

Not built; what was looked at. The induction by hand needs three programs that repeat the loop. For bitr to do it on the model itself, a path has to go on from the head of a loop with the words that the loop changes made unknown.

- **What a pass through the loop of `loop.c` writes,** from the emulator: two words of memory, `a` and `i`, at addresses relative to a frame pointer that does not change, the two registers `t0` and `t1`, and the program counter. Four words to make unknown, 256 bits; everything else is as it was when the path first came to the head.
- **What is there:** a word that is not known is a fresh input (`bv_fresh`); an array is kept as the writes that made it, so the writes of one pass are the end of a list; `-identity` already begins with every state unknown (`sym_init(1)`); a lemma is a `constraint`, and one of the form "the program counter is H implies ..." names the head of its loop.
- **What is not:** seeing that a path is at a head again; making the written words unknown there and supposing the lemma; ending a path that comes to the head once more, with the lemma checked; and saying of a bad state that is found after that that it is possible and no witness.
- **What it does to the rules:** the unknown words are no bits of a world, and the states they stand for are more than can be reached. A claim about them bounds the count from above only, the bijection as a bound, which bitr does not use so far. In worlds, those that come to the head are entered as not bad if step and exit find no bad state, and stay goals if not.
- **Where it ends:** a loop that writes through a pointer it changes has no set of written words that a pass shows; with the pointer unknown the write is to all of memory. And a lemma has to name machine words, an address and not `a`, so bitr has to say what a loop writes before anyone can guess.

## How many loops write only where they wrote before?

A path can go on from the head of a loop with the words that the loop writes made unknown only if a pass shows which words these are. Counted on traces of the emulator: for every `while` loop, with the procedures it calls and the loops inside it, the addresses that each pass of an activation writes; a loop is *fixed* if, in every activation of four passes and more, no pass after the second writes an address that no pass before it wrote. Writes to the stack below the frame of the loop are left out: what is there is dead at the head. Nothing was predicted with a number.

| program | loops with four passes and more | fixed | moving |
| --- | --- | --- | --- |
| the 18 symbolic examples, on the input `1` | 5 | 5 | 0 |
| selfie compiling a symbolic example, 2.3M instructions | 10 | 3 | 7 |

- **The loops of the examples are all fixed,** and write two addresses each.
- **Selfie's are mostly not.** Seven of ten write to the heap or to data at addresses that are new in later passes: characters into a string, entries into a table, instructions into the binary. The three that are fixed write 19 to 30 addresses, and have a third of the passes, 1,169 of 3,529.
- **It needed two corrections to count this.** By instruction and not by pass, nearly every loop looked moving, since a procedure that is called at two depths in one pass writes its frame at two addresses. And the frames of called procedures, 614 addresses that are new late, are below the frame of the loop and dead.
- **So going on from the head of a loop covers the loops that are taught, and a minority of the loops of a real program.** The rest write through a pointer or an index that the loop changes, and need a lemma about where that points before anything else, which is another and a harder thing.
- **What is small:** ten loops of 92 in selfie's source are in this run at all.

## A cut: going on from the head of a loop

Built as `-cut state value`. Predicted: on `loop.c` with its lemma, no bad state for any number of passes in under 10M work, where by hand it was 3.2M; and a wrong lemma is said to be wrong, with a state.

| model | what is asked | answer | work |
| --- | --- | --- | --- |
| `loop.c`, rotor's model | to a bound of 5,000 | 377 of 2^64 worlds decided | 1,724M |
| the same, the lemma, a cut at the head | for all bounds | no bad state; a pass writes 4 words | 1.48M |
| `tests/bitr-loop.btor2`, 32 bits | to a bound of 300 | one path at the bound | 23.9M |
| the same, the lemma, a cut at pc = 0 | for all bounds | no bad state; a pass writes 2 words | 0.43M |

- **It holds,** at half the work of the three programs by hand, since base, step, and exit are one run.
- **The four answers were each seen:** a lemma that does not hold at the head, by a world; one that a pass does not keep, by the state the pass began with, `i = 1` for "i is at most 1"; one that says too little, by a bad state that is called possible and not a witness; and the proof.
- **What a pass writes came out of the arrays as they are:** the writes since the first time at the head are the end of a list. On rotor's model they are two words of the stack and two registers.
- **The lemma for `loop.c` has to name a program counter and three indices of the stack segment.** Getting them took an hour and one wrong conversion from hexadecimal, which `-lemmas` caught at once, as a lemma that does not hold. Nobody will write such lemmas by hand for long: bitr has to say where a loop is and what it writes, in the words of the model.
- **One cut, one loop, no counting, and paths at the head are taken to come from one another.** Nested loops are unrolled inside the pass, so the three-level loop is not proven by this.

## `-loops`: where a loop is and what a pass writes

So that a lemma can be guessed without reading addresses out of a trace of the emulator. Predicted: on `loop.c` the head of the loop and the four words that a pass writes, with their values, and on the three-level loop three heads.

- **`tests/bitr-loop.btor2`:** at pc = 0 again after 2 instructions; `i` was 0 and is 1, `a` was 0 and is 2. Twice as much is there to be read.
- **`loop.c`, rotor's model:** at pc = 65972 again after 13 instructions; two registers, and elements 8179 and 8180 of the stack segment, from 0 to 1 and from 0 to 2. These are the head and the two of the three indices that took an hour to find by hand. The third, where `n` is, is not written by the loop and not said. Also said: the step of the model in which `read` takes a byte, which is a loop of the model.
- **The three-level loop:** its three heads, each with the element of the stack that counts and the word of the heap that is compared.
- **A recursion is said as well,** where a procedure is entered again, with the frame it wrote; that is no place for a cut as it is built.
- **What had to be left out:** a path that forks is at its value again in the next step and has written nothing, which is no loop.
- **Then what a pass reads.** Every step reads the instruction, the frame pointer, and every state that its own next value is a function of, so what is said is only what was read, not written, and is not one value in all worlds of the path: what is known needs no lemma. On `loop.c` that is one word, element 8181 of the stack, where `n` is; on the loop model it is `n`. Predicted was that word and no more than six.
- **So the report is enough to write the lemma for the binary.** `make cut-binary` does it without a person: the head and the three elements from the report, the nids and sorts from the model, the lemma as 15 lines, and the cut proves it.

## More than one cut: a loop in a loop

`-cut` more than once. Predicted: on `tests/bitr-loops.btor2`, a loop in a loop of up to 2^32 passes each, a cut at each head gives the proof in under 2M work, and a cut at one head alone leaves paths at the bound.

| cuts | answer | work |
| --- | --- | --- |
| at the outer head | 2 paths at the bound of 300 | |
| at both heads | no bad state however often the loops are passed | 88,539 |
| at the inner head | the same | |

- **Half of the prediction is wrong, and it is the instructive half.** A cut at the inner head alone gives the proof: every way around the outer loop passes the inner head, so one cut is on every way around. What is needed is that, as Floyd said it, and not a cut per loop.
- **The words of a cut are not what its own loop writes.** A path that ends at a cut is covered only if the paths that went on from that cut went on from any state it may be in there, and it may differ in what the loop around wrote. So a path that comes to a cut with a word that is not one of its words goes on from there with that word unknown as well, and the words grow until they do not: at the outer head from 1 to 4, at the inner head from 3 to 4.
- **What is lost with more than one cut:** which of a wrong lemma's failures it is. Once any path goes on from a cut, a lemma that fails on a state that a run does reach is said to be not kept, since all paths count as coming from a state that the lemmas allow. It is still no proof, and said so.
- **A defect of `-loops` that this showed.** It said the inner loop and not the outer. A path that comes from a fork has the value of its case written into its state after its history was begun, so its history had it at the value before. What looked like "a path that forks is at its value again and has written nothing" was that, and the rule that left it out was hiding a defect. The value is taken from the state when the path takes its step now.

## A model guesses the lemma

Three fresh instances of a language model, each with one problem, the `bitr` binary, and a guide to the commands, to the five answers of `-cut`, and to how a `constraint` is written; the lemma and all comments taken out of the models, and told not to read the repository. Predicted: the two small models are proven within 3 runs of `-cut` each, the binary within 6.

| problem | runs of `-cut` | lemma found |
| --- | --- | --- |
| `tests/bitr-loop.btor2`, one loop | 2 | at 0, `a` is `i + i` and `i` is at most `n`; the first run, without the second half, was said to say too little |
| `tests/bitr-loops.btor2`, a loop in a loop | 1 | at 0 and at 2, `a` is `t + t`, with a cut at each |
| rotor's model of the loop compiled from C\*, with its source | 1 | at the head that `-loops` said, element 8180 of the stack is twice element 8179, which is at most element 8181 |

- **It holds, and it says less than it seems.** The problems are the three that the mechanism was built on, each with a lemma of one or two lines. And none of the three guessed from bitr's reports alone, as each said itself: the relation between the words written came from the report, `a` twice `i` from "was 0, is 1" next to "was 0, is 2"; the bound, `i` at most `n`, came from reading the exit of the loop in the model or the source; and for the loop in a loop the `bad` line says the lemma outright.
- **What the report did that nothing else could:** on the binary it said which program counter is the head and which elements of which array are `i`, `a`, and `n`. The instance went from the report and the source to 15 lines of BTOR2 that were right the first time.
- **What the instances found missing,** each a small thing that can be built:
  - the answer "they say too little" prints the input and not the words of the state that the lemmas allowed, which would have shown `i` above `n`;
  - `-loops` shows one pass, and one pair of values fits `a` is twice `i` as well as `a` is `i` plus one; a second pass would tell them apart;
  - the outer loop is said to write `i` only, since the path that was first there again had passed over the inner loop; that it writes more shows only in the run with cuts;
  - the inner loop is said to read `n`, which it does not: every bit-vector state counts as read in every step, since its next value is a function of it;
  - nothing marks the step in which `read` takes a byte as a loop of the model and not of the program, and registers that are temporaries are listed like variables;
  - "halted after n instructions on all inputs that reach no bad state" is printed in a run with a cut and reads as a statement about the program.

## Three things the guessers missed, built

- **The state that the lemmas allow.** Where a bad state is reached after a cut, the words that were supposed are printed with it, as they are where a lemma is not kept. On the loop with the lemma that `a` is twice `i` alone: `n = 4294967294`, and `i = 4294967295`, which is above it.
- **A second pass.** `-loops` says a value once more when a path is there after it was said. On the one loop: `i` from 1 to 2 and `a` from 2 to 4, after 0 to 1 and 0 to 2. On the loop in a loop the second time is another path, and says what the first did not: at the outer head a pass that went through the inner loop and wrote `j`, `a`, and `t` as well, and at the inner head a way around the outer loop.
- **What is read.** A bit-vector state was logged as read whenever it was looked at, and every state is looked at in every step for its next value. A state whose next value is the state itself is taken out of the log for that next value again, and a state is logged when it is looked at and not only the first time in a step. The inner loop is no longer said to read `n`.

## The BTOR2 of others, and a baseline against other checkers

December 11. Bitr read rotor's BTOR2 only. The models of the hardware model checking competition of 2024 (HWMCC'24, 319 of its bit-vector track and 321 of its track with arrays, from Zenodo record 14156844) are what it is now measured on, with the formulas of the main track of the SAT competition of 2024 that have fewer than 50,000 clauses (188 of 400, from the benchmark database). They are kept outside the repository, in `/root/bench` on the machine of the session, with the scripts that run them.

- **What they need.** A count of operators and widths over all 640 models: 376 have a bit vector of more than 64 bits, which bitr's words, of one machine word each, do not hold; bitr says so where such a line is evaluated, and not where its sort is declared, since rotor's models have a sort of 128 bits for the multiplications of RV32M, which no RISC-U binary reaches (`make sim` found that, after the first version refused the sort). Of the other 264, all use only operators that rotor writes and five more, `ones`, `redor`, `redand`, `redxor`, and `xnor`, and besides that operands with a minus for their negation and a symbol after the operands. The parser now makes the lines of these from the operators that rotor writes, so the bit blaster and the evaluator are as they were (`parse_derived`), and all 264 parse. `tests/bitr-words-btor2.btor2` has each of them, and `make words` checks that bitr finds its two bad inputs with every switch of the words, as the reference counts.
- **A bug found on the first model.** The lines that the parser makes had no nid, and what is evaluated is remembered by nid, so two of them in one line were one value: on a model of the BEEM benchmarks bitr said bad after one step. They are numbered after the model's lines now (`number_nids`).
- **The others.** Boolector's `btormc`, from GitHub, for checking answers only, Bitwuzla, Pono's bounded model checker (`-e bmc`) on Bitwuzla, and rIC3 and AVR, the first in the word-level tracks of HWMCC'24 and a portfolio that was among the first there, as the checkers to compare with: their bounded model checkers, and their portfolios for what a bounded checker cannot answer.

**Predicted, before the baseline ran.** Bound 50, 60 seconds a model:

1. `btormc` answers, with a bad state or by reaching the bound, on at least 60% of the 264 models; bitr with `-no fork` on about half as many as `btormc`; bitr by default on fewer than 10%. The reason for the last: in a circuit every state of one bit is a choice between two constants, so `fork` splits on all of them, and on the first model the paths went from 6 to 111 to 6,292 in three steps.
2. Where two checkers find a bad state, it is at the same depth. A disagreement is a bug, in bitr until shown otherwise.
3. On the 188 formulas, kissat answers at least three times as many in 60 seconds as the loop.

To be refuted by the table itself; the time to stop is when it has run.

**The models, outcome.** Of the 264 models, `btormc` answers 156 (60%; 34 bad states, 122 bounds reached), bitr with `-no fork` 59 (22%; 14 and 45), bitr by default 31 (12%; 13 and 18). Prediction 1 holds for `btormc`, is refuted for `-no fork`, which answers 38% of what `btormc` answers and not half, and is refuted narrowly for the default, 12% and not fewer than 10%. Prediction 2 holds: no two checkers disagree about a depth, and bitr never reaches the bound where another checker finds a bad state within it. On the 59 models that both answer, bitr with `-no fork` takes 882 seconds and `btormc` 299. The others, on all 264, answered (bad states found): rIC3's bit-level bounded model checker 133 (23), `btormc` 156 (34), AVR 146 (36), Pono 140 (43), rIC3's word-level one 117 (21). rIC3 bit-level fails on the 67 models with arrays with an index of 32 bits as bitr does, allocating a terabyte; its word-level one refuses arrays altogether ("unsupport other sorts"), 32 models. So the arrays are not bitr's problem alone, and the checkers that answer most on this slice are the oldest, `btormc` and AVR, with 60% and 55%: at bound 50 and 60 seconds, a bounded model checker is mostly a SAT solver on an unrolling, and what Pono and rIC3 add is for proofs, which were not asked for. Of bitr's 205 models without an answer, 130 are out of time and 75 are the arrays with an index of 32 bits.

**The formulas, outcome.** Kissat answers 32 of the 188 formulas in 60 seconds (21 satisfiable, 11 not), the loop 19 (12 and 7), and where both answer they agree. The loop answers 4 that kissat does not answer in that time. Prediction 3 is refuted: 1.7 times, not 3. Both ran four at a time on 8 cores next to the model checkers, so a time near 60 seconds is luck either way, and these formulas are too hard for both to say much: 152 have no answer from either. The times were lost to a script that needed a program that is not installed; the formulas that either answers are run again for them.

Run again, two at a time: on the 15 that both answer, kissat takes 38.4 seconds and the loop 11.1, most of it one formula that kissat takes 34 seconds for and the loop half a second. The loop proves 4 formulas not satisfiable in 8 to 21 seconds that kissat does not answer in 60, one of them, `0ac6aaf6db` of the benchmark database (2,010 variables, 12,813 clauses), not in 110 seconds alone either, where the loop takes 10; kissat answers 17 that the loop does not. All five are small. Why the loop wins there is open, and is a question for the next profile, not a claim: the loop branches in the order of the formula for its first 10 million clauses looked at, and does nothing to a formula before it searches.

**What keeps bitr from an answer, other than time,** on the first 208 of the 264 models: 69 have arrays with an index of 32 bits, and bitr keeps an array as all its elements, the concrete evaluator for the initial state and the model checker for an array that is not initialized (which it refuses above an index of 24 bits). One more is an array initialized by an element, which the shared evaluator does not take. That is a quarter of the models that parse, all in the track with arrays, and it is a matter of how arrays are kept, not of a rule: a read of an array that nothing was written to is a value of its own, and two such reads are equal where their indices are. Where two checkers find a bad state on these 208 models, the depths are the same, and bitr never says the bound is reached where another checker finds a bad state within it. Of the others, rIC3's word-level bounded model checker refuses arrays ("unsupport other sorts").

**A first profile on a model of others.** `anderson.3` of the BEEM benchmarks (bit-vector track): `btormc`, Pono, rIC3's bounded model checker, and bitr with `-no fork` all find the bad state at depth 14; rIC3 in 1.3 seconds, `btormc` in 3.2, Pono in 3.9, bitr in 11. With `fork` bitr has no answer in 100 seconds at bound 4. Bitr's time is the loop: `propagate` 52%, `literal_value` 20%. Of 14 questions the 13 that are not satisfiable cost twice as much from one bound to the next, 21,420 undecided regions at bound 13, where kissat takes 1.6 seconds for the same formula and the loop 7.9. Each question starts from an empty formula and is asked about the bad states of its own frame only.

**Predicted: what an earlier question proved, told to the next.** Once the question at frame j is answered not satisfiable, no world of the path is bad at j, a fact about the path that is true. Conjoined to the questions of all later frames, it lets the loop propagate from the bad states of earlier frames, which it otherwise has to find again by search. Predicted on `anderson.3` with `-no fork`: the conflicts in total from 34,829 to at most 17,000, and the time from 11 seconds to at most 6. The cheapest experiment: the conjunction in a copy of bitr, one path only, without the switch. Stop: if the conflicts do not halve, the idea is dropped and that is written here; one hour.

**Refuted.** In the copy, on `anderson.3`: 23,404 conflicts instead of 34,829, a third fewer and not half, and 9.6 seconds instead of 13.9 on a machine that ran the baseline at the same time. On five models of the `dblclockfft` family, which bitr answers with `-no fork` in 2 to 40 seconds: 41, 40, and 40 conflicts as before, 8,445 as before, and 14,501 instead of 14,129. The bad states of earlier frames are not what the loop searches for again; dropped, not in the repository. What the next question has to say is where the conflicts of a frame come from, before anything is told to them: the formula of a frame is the whole unrolling, so the questions share all but one frame, and what was learned about the shared part is what is thrown away.

**Predicted: a clause that is not looked at, where its other watched literal is true.** Counted in a copy: of the entries of watch lists that `propagate` goes through, 58% on `anderson.3` with `-no fork` (245.6 of 422.6 million), 58% on the formula of its frame 13 alone, and 56% on `dblclockfft_butterfly_ck1-p355`, are clauses whose other watched literal is true, and for each of them the clause is read from memory to find that out. With that literal kept next to the clause in the watch list (a blocking literal, Chu, Harwood, Stuckey 2008), the list says so without the clause. It changes no decision: the same regions, conflicts, and answers, and the same measure but for less time per unit of work. Predicted: at least 25% less time on `anderson.3` with `-no fork` to bound 20 and on the formula of its frame 13 with `-sat`, both on an idle machine. As a switch, `block`, off with `-no block`, a rule of the bracket that keeps the count; the margin it must have on the yardstick is that it costs no instance more than noise and wins 25% where the loop's time is more than half of the run. Stop: one session; if the time does not drop by 15%, it is taken out again and written here.

**Refuted.** Pinned to one core, with the comparison run on the others, alternating: on `anderson.3` to bound 20 with `-no fork` the median of three runs is 10.2 seconds with `block` and 11.4 without, 11% less; on the formula of its frame 13 the median of five is 5.5 and 6.9 seconds, 20% less. The work is 2.4 and 2.6 times less, the instructions only 10% and 16% less: a clause that is not looked at was cheap to look at, since it was in the cache already. The search was not the same either, 33,799 conflicts instead of 34,829, since a blocker that is true need not be the other watched literal of the clause any more, and the clause then keeps watching what it watched. Taken out; see below.

**What one frame's question could hand to the next: a first count, which does not count it.** A learned clause of the question of frame k holds in the question of frame k + 1 if it follows from the definitions of the gates alone, and not from the unit clause that says a bad state is reached at k. The trace names, for each learned clause, the clauses it was resolved from, so the count looked free: on the formulas of `anderson.3` at frames 9 and 11, 658 and 6,427 clauses learned, and none names the unit clause. That says nothing. What follows from units at level 0 is on the trail of the checker of traces before any clause is learned, and a learned clause is checked against that trail, so a clause that rests on the unit through level 0 names no clause for it. To be counted with the bad state supposed first, as a decision and not as a unit, where a learned clause that rests on it has its negation in it.

**Predicted: what one frame learns, kept for the next, measured outside bitr first.** With the bad state of a frame given as an assumption and not as a unit, every clause learned follows from the definitions of the gates alone, and the gates of frame k are gates of frame k + 1, so all of it may be kept. Whether keeping it pays is a question for a solver that already can: CaDiCaL on the questions of bitr, written with the variables numbered by gates of the graph, asked once each from nothing and once in a row as one incremental run (`p inccnf`, the bad state of each frame an assumption). Predicted on `anderson.3`, frames 0 to 14: the incremental run takes at most half the conflicts and half the time of the separate runs together. If it does, incrementality is the next switch of the loop, with a margin stated before it is built; if not, it is dropped and the next profile decides. Stop: one hour, and the count on two more models of those bitr answers with `-no fork` in more than 10 seconds.

**Refuted on `anderson.3`, and not on a model of 48 frames.** CaDiCaL 1.7.3 on one core; the clauses of all frames first and then the bad states as assumptions in order, which answers the same questions, since a definition of a gate is true of every frame. The frames share all but the 10,449 clauses of the last frame.

| model | frames | separate: conflicts, seconds | in a row: conflicts, seconds |
| --- | --- | --- | --- |
| `anderson.3` | 14 | 14,608, 3.2 | 9,825, 1.7 |
| `qspiflash_dualflexpress_divfive-p020` | 48 | 27,096, 4.8 | 1,257, 0.3 |
| `pc_sfifo_1+token_ring.05` | 6 | 733, 2.3 | 494, 1.6 |

On `anderson.3` two thirds of the conflicts and half the time, where at most half of both was predicted. On `qspiflash` a 21st of the conflicts and a 17th of the time: there what a frame learns is most of what the next frame needs. The gain looks like it grows with the number of frames, and most of the models that bitr does not answer in 60 seconds go to bound 50.

**Predicted: in a row on all models bitr answers slowly.** On the 24 models that bitr with `-no fork` answers in more than 10 seconds at bound 50, CaDiCaL in a row takes at most a third of the time of CaDiCaL frame by frame, in total over the models. If it does, incremental questions become the next switch of the loop, with half of bitr's own time on these models as the margin, stated now. Stop: the run, at most ten minutes a model.

**Held.** Of the 24 models, 22 ask the loop at all; `cal75` and `a16-p113` are answered by evaluation alone. Over the 22, CaDiCaL frame by frame takes 862.9 seconds and 492,839 conflicts, in a row 229.2 seconds and 125,913 conflicts: 27% of the time, where at most a third was predicted, and 26% of the conflicts. By model the time in a row is from 3% to 64% of the time frame by frame, 9% in the median; the most is `dblclockfft_butterfly_ck1-p171`, 107 seconds of 166, and `anderson.3` is the second most. Not all of it is what was learned: on two `dblclockfft` models both take the same 41 and 40 conflicts and in a row is 6 and 11 times faster, which is the formula read and simplified once instead of once a frame. Bitr does both a frame: it encodes the whole cone again in `cnf_solver` and starts the loop from nothing. So the next step is the switch, and the margin is the one stated: half of bitr's own time with `-no fork` on these 22 models, and no instance of the yardstick slower by more than a tenth.

**Draft of the switch, before code: `carry`.** With `carry` the formula of the loop outlives a question: its variables are the gates of the graph, numbered once, a gate's three clauses are added the first time a cone reaches it, and a question is a literal that the loop supposes first, at level 1, instead of a unit at level 0. What it learns follows from the definitions of gates alone and is kept for the next question, subject to `reduce`; a clause learned at level 1 that rests on the question has the question's negation in it and stays true. It is off when counting, as `restart` and `jump` are: a count needs the region of all worlds for its question alone, and with a question supposed the ledger is a report. Open, and for ck: whether the formula is one for the whole run, so that every question of `fork` shares it as well, or one for the frames of `-no fork` only, where it was measured. One for the run is the simpler statement, the formula of the loop is the graph, and costs gates that a question does not reach, which the loop does not split on unless what it learned names them.

**Before `carry`, a profile of the slow models themselves.** `perf` on three of the 22 models, `-no fork`, bound 50: the loop's search, `propagate`, is 3% to 11% of the time. The rest is two things that grow with size and not with search. `estimate`, which looks at every variable for the open one of most activity at every split: 71% on `qspiflash_dualflexpress_divfive-p020`, 35% on `a16-p074`, 15% on `dblclockfft_butterfly_ck1-p259`. And `bv_equal` with `bv_intern`, the table of bit vectors: 12%, 54%, and 58%. A count on `a16-p074`: 191,063 bit vectors interned, 7,543,855,971 comparisons, 39,000 a vector, in a table that is never more than half full. `bv_hash` adds the last literal of a vector after the last multiplication and keeps the bits from the 17th on, so vectors that differ in their last literal by less than 65,536 have one slot, and a vector of one bit is all last literal.

**Predicted: a hash that spreads the last literal.** Multiplying after adding each literal, and folding the high half of the hash into the low half, which is the part the table uses: on `a16-p074` at most 2 comparisons a vector instead of 39,000, and over the 22 models bitr with `-no fork` at bound 50 at least 30% less time in total. Regions, work, and kept do not change in any check, since which vector is found for a vector does not depend on where it is in the table; work does not count comparisons. It changes no rule and no count, so it is a repair and not a switch. Stop: if comparisons do not fall below 2 a vector, the hash is not the cause; one hour.

**Held.** On `a16-p074` 145,851 comparisons for 191,063 vectors, 0.76 a vector, and 26 seconds instead of 43. Over the 24 models, the old and the new bitr side by side on two cores, each model with both: 705 seconds before and 438 after, 38% less, where at least 30% was predicted; regions, work, and kept are the same on every model and in `make reversible`. Most where the formula is made: `cal75` from 9.0 seconds to 0.09 and `a16-p113` from 15.7 to 0.12, the two that ask the loop nothing; the `dblclockfft` models a half to a quarter. Least where the time is the loop's: `anderson.3`, `qspiflash`, `pc_sfifo`, and `jm2006` by 1% to 12%. What is left on those is `estimate`.

**Predicted: `estimate` from a heap.** A count first: on `qspiflash_dualflexpress_divfive-p020` `estimate` is asked 322,310 times and looks at all 40,884 variables each time, 13 billion looks; on `jm2006` 26.7 billion; on `anderson.3` 218 million, since after 10 million clauses `branch` gives up and the first open variable is found early. A heap of the variables, by activity and among equal ones by number, gives the variable that the scan gives, so the loop splits as before: taken from the top, an assigned variable is dropped, a variable unassigned is put back, a bumped one moves up, and when all activities are halved the heap is made again. Predicted: regions, work, and kept the same everywhere; `qspiflash-p020` from 22.5 seconds to at most 8, `jm2006` from 42 to at most 15, and the 24 models from 438 seconds to at most 330. Like the hash it changes no rule and no count, it is how `branch` finds its variable, so it is a repair and not a switch; ck may say otherwise. Stop: two hours.

**Held, by more than predicted.** Regions, work, and kept the same on all 24 models and in `make reversible`. The 24 models from 461 seconds to 175, 62% less, where at most 330 was predicted; `qspiflash-p020` from 23.1 seconds to 4.1, `jm2006` from 44.0 to 3.8, `pc_sfifo` from 29.0 to 1.0, the `a16` models a fifth of what they took. `anderson.3` takes what it took, 11 seconds, and so does what `branch` gives up on. With the hash, the 24 models take a quarter of what they took this morning, and `carry` has to be measured again from here: what is left is more of the loop's own search.

**Predicted: the HWMCC table again, with both repairs.** Of the 264 models at bound 50 and 60 seconds, bitr with `-no fork` answered 59 and with `fork` 31. Of the 130 that `-no fork` ran out of time on, those with most of their time outside the loop now take a fifth to a hundredth of it. Predicted: `-no fork` answers at least 85 and `fork` at least 40; bad states at the same depths as `btormc`. Stop: the run.

**Predicted: the first open variable without a scan from the first.** A profile of four models that `-no fork` still runs out of time on, one of each family: `estimate` is 81% of the time on `Problem05_label46+token_ring.12`, 33% on `Problem03_label51`, 6% on `dijkstra-u_valuebound1`, and 2% on `a03`. On the first two `branch` has given up, and the first open variable is found by looking from variable 0 at every split. Kept instead: the lowest variable that may be open, moved up past assigned variables when one is asked for and down to a variable that is unassigned below it. It gives the variable the scan gives. Predicted: regions, work, and kept the same on the 24 models and in `make reversible`; on `Problem05_label46+token_ring.12` at least 4 times the regions in 60 seconds. Stop: one hour.

**Held.** Regions, work, and kept the same on the 24 models and in `make reversible`. A run that runs out of time prints no measure, so the regions in 60 seconds are counted by what a profile says: `propagate` from 9% to 62% of the 60 seconds on `Problem05_label46+token_ring.12`, 6.7 times the search, and `estimate` no longer in the profile. On the 24 models, which `branch` does not give up on, nothing changes: 148 seconds against 156.

**The HWMCC table again: refuted, and memory is the new limit.** With the hash and the heap, `-no fork` answers 68 of 264, where at least 85 was predicted, up from 59. Nine models it ran out of time on it now answers to the bound, and 14 that it ran out of time on it now runs out of memory on, at 9 to 14 GB, where kept says 80 MB at most: `minepump_spec3_product45`, kept 10,152,027 words, holds 7.4 GB. `reset_formula` makes the memory of the loop for exactly the variables of the formula at hand when it has more than any before, and the memory before is not given back; the formula of a frame has more variables than the one before, so a run of 50 frames makes it 50 times, each larger. Predicted: with the memory made for twice as many variables each time, `minepump_spec3_product45` at most 1.5 GB, regions, work, and kept the same everywhere, and of the 14 at least half answered or out of time again instead of out of memory. Stop: one hour.

**Half held.** With the memory of the loop made for twice as many variables each time, `minepump_spec3_product45` holds 1.37 GB instead of 7.4, where at most 1.5 was predicted, and takes 7.7 seconds instead of 32, since memory that is made is also cleared. But the `pals_lcr` and `eca` models still hold 11 GB, and for another reason: their gates. `pals_lcr.6.1+Problem12_label09` has 293 signed divisions, 141 signed remainders, and 112 multiplications of 32 bits a step, which `fold` makes constant only where the operands are; at bound 2 the graph has 16 million gates, and the gates are what the memory is (a heap profile: `grow_words` for the arrays of the graph). The prediction for the 14 is not counted: the run was stopped when the machine ran low on memory. What is open there is what words cost as bits, not how memory is kept.

**The table with both repairs, `fork`.** 35 of 264 (from 31), where at least 40 was predicted: refuted. 109 runs end in no answer, most of them out of memory, with the binary before the memory of the loop grew by doubling and two runs at a time on 15 GB. All 27 bad states that bitr finds in both modes are at the depths that the other checkers find. With `-no fork` 68 of 264 and with `fork` 35, against 156 for `btormc`: the repairs moved bitr by a seventh, and what keeps it from the rest is now memory for gates of wide arithmetic, arrays of 32-bit index, and the loop's own search.

**What `btormc` answers and bitr does not, after the repairs.** 88 models: 42 with arrays of 32-bit index, 3 out of memory, 43 out of time. On none of the 12 models that the gates of wide arithmetic make bitr run out of memory on does any other checker answer in 60 seconds, so that is not where bitr is behind. A profile of 8 of the 43, one in five: `propagate` and `literal_value` are 60% to 80% of the time on every one, `estimate` and the table of bit vectors are gone. What is left is the loop's search, which is where `carry` is aimed, and the arrays.

**ck, 2026-12-12: go on arrays of 32-bit index, and `carry` with one formula for the whole run.**

**Predicted: arrays kept as what was written to them.** All 42 models of arrays that `btormc` answers and bitr does not end in the same place: `eval_init` of `btor2.h` makes an array of 32-bit index initialized to zero as 2 times 2^32 words, its elements and whether each is symbolic. Kept instead, for an index of more than 24 bits: the elements written, in a table, and zero for the rest; up to 24 bits it stays as it is, which is what rotor's models use. In bitr, a read of such an array at an address that is not known is a choice over the elements written, ending in zero, instead of over all 2^32. Predicted: of the 42, at least 20 answered with `-no fork` at bound 50 in 60 seconds, at the depths of `btormc`; nothing changes in `make reversible`. Stop: if fewer than 10 are answered, the next profile says why; one day.

**Refuted before it was measured: the 42 need equality of arrays.** Built in the lab (local branch `arrays-lab`, commit `2a7b9730`): in `btor2.h` an array of more than 24 index bits keeps the elements written in a table and is zero elsewhere; in bitr a free one is kept as its reads, a value per read that is an earlier read's value where the indices are equal and free bits otherwise, only when nothing is declared, and a read of a concrete one at an index that is not known is a choice over the elements written; an input of array sort is a free array, a new one each step. With it every one of the 42 gets past `eval_init` and stops at the next thing: all 42 compare whole arrays. They are the sosylab encoding of a program's memory: the next value of `mem` is an input `mem.next`, and each edge of the program says either `mem == mem.next` or `mem.next == write(mem, a, v)`. Equality of arrays is a statement about all 2^32 indices. For whether it has an exact finite form when one side is a free input that nothing else constrains, and none in general (two equalities on one input say the two other sides are equal everywhere). Which form, if any, is for ck.

**ck, 2026-12-12: arrays wait; `carry` first.**

**Predicted: `carry`, with what bitr is now.** The design, smaller than the draft: the formula of the loop is one for the whole run of a model, of the gates that questions have reached so far, each a variable from the first time a cone reaches it, with its three clauses added then. A question is still a unit clause, which the next question takes out again, and every question begins at level 0 with nothing on the trail. What changes is `learn`: with `carry` a literal that is false at level 0 stays in the clause learned, behind the others, instead of being left out because it is false in all worlds of this question. Then every clause learned follows from the definitions of gates, by the clauses its `h` line names, and is true in every later question. Off when counting, as `restart` and `jump` are. Predicted on the 22 models where CaDiCaL in a row took 27% of the time: bitr with `-no fork` and `carry` at most half the time of bitr without it, in total, which is the margin stated before; on `anderson.3` at most two thirds; no instance of the yardstick slower by more than a tenth; the same bad states at the same depths. Stop: if after two days it does not win by the margin, it is taken out.

**Half of `carry`, measured in a copy: 21%, where half was predicted.** The copy keeps what was learned and not the formula: each question is encoded from nothing as before, a clause learned keeps its literals false at level 0, and after a question the clauses learned of at most 32 literals are kept as literals of the graph and added to every later question whose cone has all their gates. Same answers on the 24 models; 141 seconds without and 111 with, 79%. Where the time is the loop's search the regions fall by 5 to 20 times: `qspiflash` from 3.8 seconds to 0.4, the `a16` models to a third, `jm2006` from 2.9 to 1.3, `minepump` from 7.1 to 3.8. The `dblclockfft` models are half of the total and do not move: on `-p167`, 91 regions in 5 seconds, `attach` is 25% and `examine` and `propagate` most of the rest, which is the formula of a frame watched, examined, and propagated from level 0 again for every question; on `-p063` the regions grow from 110,000 to 552,000. The other half of `carry` is the formula kept as well, which is what CaDiCaL in a row did; that comes next, within the two days.

**The whole of `carry`, in a copy: held.** The formula of the loop is one for the run: a gate is a variable from the first question whose cone reaches it, its three clauses are added then and examined with the question, a question adds its unit, the unit of false, and the units learned before, and takes the units of the question before out; learned clauses keep their literals false at level 0, and what decides when learned clauses are forgotten, and the activities, go on from question to question. Two things had to be found: the clauses added for a question are watched only once `examine` has looked at them, so a question examines from the first clause it added, and with `reduce_limit` begun again at every question `forget` looked at all clauses of the run for every few conflicts, 81% of the time on `anderson.3`. The 24 models: 132 seconds without and 58 with, 44%, where at most half was predicted; `anderson.3` from 10.8 to 1.7, where at most two thirds was; `qspiflash`, `a16`, and `minepump` 5 to 25 times faster, the `dblclockfft` models a half to a fifth; slower only `pc_sfifo`, from 0.9 to 1.2. The same answers on all 24. Next: `carry` as a switch, with its check, and the yardstick.

**Reads at a constant index walk all writes, predicted.** The largest row of the yardstick, `loop-64` with RISC-R, 11 seconds, spends 57% in `bv_is_constant` and 16% in `arr_read`: a read at a constant index goes back over every write at another constant index, and tests the 64 bits of each index. Counted: 309,855 reads, all at a constant index, go back over 2,064,320,170 writes, up to 70,995 for one read; with RISC-U 79,381 reads over 244,418,421. None of it is counted as work, which is why the measure did not show it. Where such a walk ends, from a given write and for a given index, does not depend on the path, so a table of it holds on all paths, and a read then goes back only over the writes since the read before at its index. Prediction: the measures stay the same on all rows; the writes gone back over on `loop-64` with RISC-R fall below 10 million, and its time from 11 seconds to at most 2.5; the yardstick where all answer from 28.6 seconds to at most 21. The cheapest refutation is the count of writes gone back over with the table, before timing anything. Stop: if the count does not fall by a factor of 100, or after half a day.

**Reads at a constant index: refuted, and why.** With the table, the writes gone back over on `loop-64` with RISC-R fall from 2,064,320,170 to 201,617,910, a factor of 10 where 100 was predicted, and the time from 10.9 to 8.4 seconds; the measures stay the same. Of the 309,855 reads, 76,184 arrive at a read before at their index; most of the rest go back over fewer than 4 writes, and 15,000 over more than 4,000 each, which is almost all of what is left. Those are reads of words that no write has touched: RISC-R's history takes a new word every pass (0xd72, 0xf66, and on by 500 bytes), the read before its write goes back over all writes of the run to the base, and the table cannot help where nothing was read before. Next prediction: with every write knowing the first write before it that is not at a constant index, or the base (one word per write, set when the write is made), and a set of the constant indices ever written, a read at an index never written goes there at once. The writes gone back over fall below 10 million; `loop-64` with RISC-R to at most 2.5 seconds; the yardstick where all answer from 28.6 to at most 21; the measures the same. Stop: as before, if the count does not fall below 10 million, or by the end of the day.

**Reads at a constant index: held on the count and the yardstick, not on the time of the row.** With the first array below every write that is not a write at a constant index, and the set of the constant indices ever written, 141,095 of the 309,855 reads on `loop-64` with RISC-R go there at once, and the writes gone back over fall to 1,779,335, below the 10 million predicted. The yardstick where all answer from 28.6 to 20.9 seconds, where at most 21 was predicted; `loop-64` with RISC-R from 10.9 to 3.2, where at most 2.5 was. The measures stay the same, and `make reversible` passes. It is not a switch: like the hash of bit vectors it takes out work that was not counted, and changes nothing that is. What the row spends its time on now is `get_string`, 32%.

**Every step looks at every line, predicted.** On `loop-64` with RISC-R, 3.2 seconds now, `path_successors`, `path_step`, and `check_bads` take 54% of the time of the build that inlines (the 32% of `get_string` in the build that does not is the accessors of lines, folded into one function by gcc): each looks at all 3,153 lines of the model in every step for the 25 `bad`, the 22 `next`, and the one `constraint` among them, which is about 800 million lines looked at in 83,404 steps, and none of it counted as work. Prediction: with the lines of each kind listed once, when the model is loaded, the three take less than 5%, `loop-64` with RISC-R from 3.2 to at most 1.8 seconds, the yardstick where all answer from 20.9 to at most 17, and the measures stay the same. Stop: if the three still take more than 10%, or by the end of the day.

**Every step looks at every line: held.** With the `next`, `constraint`, and `bad` lines listed once when `bmc` begins, in the order of their nids as before, `path_successors`, `path_step`, and `check_bads` take less than 2% each on `loop-64` with RISC-R, where less than 5% was predicted; the row from 3.2 to 1.45 seconds, where at most 1.8 was; the yardstick where all answer from 20.9 to 15.6 seconds, where at most 17 was. The measures stay the same, and `make reversible` passes. With the reads at a constant index the yardstick is at about half of what it was this morning, and neither was work that the measure counted. First now is `bv_intern`, 22%.

**Pops of a heap in variable order, and the index of a write tested again, predicted.** The largest row of the yardstick now, `nested-recursion-fail-1-35` with RISC-R, 2.9 seconds: 109 questions with 9.9 million clauses, 6,509 splits and 36 conflicts in all, so the time is in making and propagating formulas, not in search. Two things in its profile are not work. `heap_pop` is 8.7%: 2.06 million pops for 6,509 splits, an assigned variable dropped from the top at the cost of the height of the heap, almost all of the 184,290 variables of a formula being assigned at level 0. Until the first conflict of a question all activities are zero, and the heap is the variables in order, so its top is the first open variable, which `estimate` keeps anyway. And `bv_is_constant` is 5.9%, from `skip_writes`, which tests the 64 bits of the index of every write it goes back over, 4 million times, where `arr_write` knew it when the write was made. Prediction: with `estimate` taking the first open variable while no activity of the question has been bumped, and whether the index of a write is constant kept as a word of the write, both under 1%; the row from 2.9 seconds to at most 2.5; the yardstick where all answer from 15.6 to at most 15.0; the measures the same, since the variable split on is the same. The cheapest refutation, before code: the pops made before the first conflict of their question, at least 90% of the 2.06 million. Stop: if the count is under 90%, the heap part is not built; half a day.

**Pops of a heap in variable order: refuted by the count, not built. The index of a write: built, and less than it looked.** Of the 2,060,872 pops on the row, 1,565,150 come before the first conflict of their question, 76%, where at least 90% was the condition for building it; the pops after a conflict would also grow by the variables left in the heap before it, so the heap part was not built. Whether the index of a write is constant is now a word of the write, set by `arr_write`, and `skip_writes` reads it instead of testing 64 bits: `bv_is_constant` is gone from the profile, but the row takes 4.5% fewer instructions and cycles and no less time measurably, 2.60 seconds against 2.61, where at most 2.5 was predicted for both parts. The profile that predicted 5.9% was of a build without inlining under `callgrind`, which counts every call; `perf` on the build that is measured says 3%. Kept as a repair, since nothing counted changes and `make reversible` passes; ck may take it out. From here on the profile that predicts is `perf` on the `-O3` build. What that profile says now of the row is `propagate` 21%, `attach` 9%, and `heap_down` 8%: the formula of a question watched and propagated from level 0, which is what `carry` was for.

**The HWMCC table with the reads and the lines.** At bound 50 and 60 seconds, with the binary of the line lists: `-no fork` answers 72 of 264 (from 68) and `fork` 37 (from 35). None that was answered before is lost. New: `dblclockfft_butterfly_ck3_r0-p079` and `ck3_r2-p085` with `-no fork`, and in both modes `circular_pointer_top_w64_d8_e0` and `zonotope_2`. The bad state of `circular_pointer` is at depth 11, where AVR, Pono, and rIC3 find it; `btormc` reports none up to the bound there. All other bad states found in both runs are at the same depths.

**Predicted: the heap made at the first split, of the variables open then.** `perf` on the `-O3` build: `heap_down` is 9.6% of `recursive-factorial-fail-1-35` with RISC-R and 7.7% of `nested-recursion-fail-1-35`, both with formulas of about 180,000 variables, almost all assigned at level 0 by `examine` and `propagate` before the first split. `reset_formula` puts every variable in the heap, and `estimate` drops each assigned one from the top at the cost of the height of the heap. A variable assigned at level 0 is never open again in its question, and no activity is bumped before the first split, since a conflict before it ends the question; so the heap made at the first split, of the open variables in order, has the top the heap has now, and the loop splits as before. Prediction: the pops of variables assigned at level 0 are at least 70% of all pops on both rows, which is the cheapest refutation and comes first; then `heap_down` and `heap_up` together under 3% on both rows, both rows at least 6% fewer cycles, and the measures the same everywhere. Stop: if the count is under 70%, it is not built; half a day.

**The heap made at the first split: held on the count and on one row, refuted on the other.** Of the pops, those of variables assigned at level 0 are 71% on `nested-recursion` and 84% on `recursive-factorial`, at least 70% as predicted. With the heap made at the first split, of the variables open then, and an unassigned variable put back only once it is made, the measures are the same on both rows, on the yardstick, and in `make reversible`. `nested-recursion` with RISC-R takes 8.6% fewer cycles, `recursive-factorial` 4.4%, where at least 6% was predicted for both; `heap_down` and `heap_up` are 4.6% and 5.2%, where under 3% was. What is left of them are the variables implied after a split, which drop from the top as before. The yardstick by default from 15.64 to 15.21 seconds, all 66 answered and none wrong; `nested-recursion` with RISC-R from 2.90 to 2.36. Kept as a repair. Of what the profile shows now on these rows, `propagate` and `attach` are a third, the formula of each question watched and propagated from level 0, and 5% to 8% is the kernel clearing pages that the graph and the loop touch for the first time as they grow.

**What a question costs on the rows of the yardstick, counted, and `carry` measured again, predicted.** On `nested-recursion` and `recursive-factorial` with RISC-R, a question's cone is 30,000 to 39,000 gates, 109 and 53 questions; the root's conjunction, the and-nodes reached from the root through plain literals, is 0.5% of the cones, and at the first split 46% and 36% of the variables are still open. So it is not a conjunction that `propagate` takes apart at level 0; it is the cone itself, encoded, attached, and examined again for every question, for about 60 splits a question. That is what `carry` takes out, and it was measured before the four repairs of today, which all make the formula per question cheaper and not `carry`. Predicted: `carry` (commit `4213b54` of `carry-lab`, put on today's code in the local branch `carry-lab2`, the only change that the heap of `carry` counts as made) misses its margin again, by more: on the 24 models between 55% and 65% of the time without it, where at most 50% is the margin; the yardstick by default slower with it, not faster. If it does reach 50%, it comes back as a switch. Stop: the two runs, under an hour; it stays in the lab otherwise.

**`carry` measured again: held, it misses by more.** On the 24 models, with the same binary with and without `-no carry`, 122.9 seconds without and 76.1 with, 62%, where 55% to 65% was predicted and at most 50% is the margin; the same answers on all 24. Where it wins it wins as before, `qspiflash` and `a16` 10 to 20 times; where it loses it loses more: `anderson.3` 12.9 against 11.4, `gauss_sum` 5.8 against 4.3. The yardstick by default 16.45 seconds with it and 15.13 without, all 66 answered, and the two rows of many questions with RISC-R the most: `nested-recursion` 3.67 against 2.50, `recursive-factorial` 1.47 against 1.15. It stays in the lab (local branch `carry-lab2`). On these rows the formula of the whole run has a variable's watch lists full of the clauses of gates of other questions, and the formula per question is now cheap enough that `carry` cannot pay for that.

**Predicted: `block`, a literal of the clause next to it in the watch list.** On the models where the loop's search is the time, `propagate` is 60% to 80% of it, and most of what it does is look at a clause only to keep it: of 422 million clauses looked at on `anderson.3` with `-no fork` at bound 50, 246 million, 58%, are true by their other watched literal; on `nested-recursion` with RISC-R 49%. Each such look loads where the clause begins and its first literal from memory that the list does not hold. With `block`, an entry of a watch list is the clause and the other literal it watched when it was attached, and a clause whose entry has a true literal is kept without being looked at and without being counted. It changes which literal a clause watches when that literal is true and the other is not, so the order of implications, the search, and the measure, and it is a switch: a rule of how `propagate` finds the clauses to look at, and with `-no block` the loop is what it is now. Predicted: on the 24 models with `-no fork` at bound 50, at most 80% of the time without it, in total, which is the margin; on `anderson.3` at most 75%; the same answers; no row of the yardstick slower by more than a tenth. Stop: if a build that keeps the literal and looks at the clause anyway is not within 5% of the time it is now, the layout costs more than it saves; one day.

**`block`: refuted by its stop criterion.** Built (local branch `block-lab`, commit `079ef53d`). With `-no block` regions, work, and kept are those of the code without it, and the layout of two words an entry costs 4% of the cycles on `nested-recursion` and 6% on `anderson.3`, where within 5% was the condition. With `block` the clauses looked at on `anderson.3` fall from 428 million to 190 million, but the regions grow from 82,081 to 86,308, since a clause kept by its blocker keeps watching a false literal, and the cycles and instructions stay where they were, 39.6 billion cycles against 39.9 and 48.0 billion instructions against 48.2, where at most 75% of the time was predicted. A count on the code without it: on `anderson.3` the 422 million entries of the watch lists that `propagate` goes through are all looked at, none is stale, and the search for another literal to watch takes 183 million steps more; `propagate` is 74% of the time, about 60 instructions a step. Where those instructions go, if not to the looks that `block` takes out, a profile by instruction has to say, and `perf annotate` crashes on it. Taken out.

**Where `propagate`'s instructions go on `anderson.3`, and a prediction: `minimize`.** `callgrind` by line on the `-O3` build, `-no fork` at bound 50: 48.2 billion instructions, `propagate` 63% of them and `imply_by` with what it calls 13%. 309 million literals are propagated in 82,081 regions and 34,829 conflicts, about 8,900 a conflict, and 158 million of the 422 million clauses looked at imply a literal. Per conflict that is 0.31 milliseconds, where CaDiCaL took 0.22 frame by frame; what CaDiCaL does not take is the conflicts, 14,608 against 34,829. So the time is in the search, and the loop is not slow at what it does. One thing the loop does not do that every CDCL solver since MiniSat does: a learned clause is not made smaller. A literal of it whose implying clause has no other literal than literals of the learned clause and literals false at level 0 follows from them and can be left out, and the clause is still resolved from the clauses its `h` line names, with the implying clause added. Predicted: such literals are at least 15% of the literals learned on `anderson.3`, which is the cheapest refutation and comes first, before the switch; with `minimize`, a rule of `learn`, the 24 models with `-no fork` at bound 50 at most 85% of the time without it, which is the margin, `anderson.3` at most 75%, the same answers, and no row of the yardstick slower by more than a tenth. Stop: if the count is under 10%, it is not built; one day.

**`minimize`: held on the count, refuted by a factor of three on the time.** Of the 4,503,597 literals learned on `anderson.3`, 2,005,049, 44.5%, have an implying clause of literals seen and literals false at level 0, where at least 15% was predicted. Built (local branch `minimize-lab`, commit `1149cc91`): the literals are left out, and the trace names their implying clauses first, in the order of the trail, before the clauses of the resolution; `make ledger` passes, and `make solver` replays all 351 answers. With `-no minimize` the measures are those of the code without it. `anderson.3` from 11.1 seconds to 10.0, where at most 75% was predicted, with the conflicts from 34,829 to 32,586 and the words kept halved. But the 24 models take 283.5 seconds with it against 125.9 without, 2.25 times, with the same answers but for `a16-p074`, which runs out of 120 seconds: on `dblclockfft_butterfly_ck1-p063` the regions grow from 109,991 to 3,253,030, on `-p171` from 1.3 to 2.1 million. Taken out. Open: why shorter clauses make the search of `dblclockfft` and `a16` 30 times longer, where every CDCL solver gains by them; the jump, which goes back further with fewer literals, and the activities, which are bumped for the literals left out as well, are the two places to count first.

**Restarts, a probe and a prediction.** On `dblclockfft_butterfly_ck1-p063`, `-no fork` at bound 50, the minimize build: 3,253,030 regions with `minimize`, 113,346 with `minimize` and `-no restart`, 104,919 with neither; `-no phase` makes it worse, and `-no jump` runs out of 60 seconds with or without. So what `minimize` sets off is in `restart`. And without `minimize`, `-no restart` takes the work of this model from 244 million to 106 million. Predicted: the restarts of the loop, 32 empty regions and then half as many again each time, begun again at every question, cost more than they save on the 24 models: with `-no restart` at most 90% of the time, the same answers. If so, `restart` is what to change, and not off by default before the yardstick says so too. Stop: the run.

**Restarts: held, and a prediction for when.** With `-no restart` the 24 models take 83.6 seconds against 127.2, 66%, where at most 90% was predicted, with the same answers; the `dblclockfft` models a half to a quarter, `jm2006` two thirds. But on the yardstick some rows need restarts: `memory-access-fail-1-35` with RISC-U from 0.02 seconds to 0.49, `invalid-memory-access` to 0.27, `recursive-factorial` with RISC-R from 1.15 to 1.35, though all rows together are faster, 14.73 against 15.21. So restarts are not to go, but to come later. The loop restarts after 32 empty regions and then after half as many again each time, and begins at 32 again at every question. A probe with the first limit 128, 512, and 2048 instead of 32, on `dblclockfft_butterfly_ck1-p171`, `jm2006`, `anderson.3`, and `memory-access` with RISC-U: 15.1 seconds becomes 7.4, 6.2, and 5.6; 2.8 becomes 2.0; 10.9 becomes 9.9, 10.3, and 10.7; 0.02 stays. Predicted, with 512: the 24 models at most 75% of the time with 32, the same answers; the yardstick by default no slower in all, and no row slower by more than a tenth and 0.05 seconds. It changes the number a rule begins with, not the rule, and the ledger with `-no jump` is a check with any number. Stop: the two runs.

**The first restart after 512 empty regions: held.** The 24 models 84.4 seconds against 124.8, 68%, where at most 75% was predicted, with the same answers; `dblclockfft` a third to a half, `jm2006` two thirds, `pc_sfifo` the only one slower, 0.83 against 0.73. The yardstick by default 15.17 seconds against 15.21, all 66 answered and none wrong. Two rows looked slower, `nested-recursion` and `recursive-factorial` with RISC-R, in a run next to the 24 models on two cores; alone, three times each, they take the time they took, with the same regions, work, and kept, since they never restart. `make reversible` passes. What the 30 times more regions of `minimize` were is still open; with this limit it is to be measured again.

**ck, 2026-12-12: go on a formula kept from question to question that watches only the clauses of the question.**

**Refuted by a count before it was built.** `carry` on today's code (local branch `carry-lab2`, commit `573e7011`), the clauses that `propagate` looks at which have a variable outside the cone of the question at hand: on `nested-recursion` with RISC-R 29% of 11.1 million, on `recursive-factorial` 29% of 6.4 million, on `anderson.3` 0.06% of 426 million, on `gauss_sum` 0.01%, on `dblclockfft_butterfly_ck1-p063` 0.5%. On the 24 models there is nothing to take out. On the rows of the yardstick where `carry` loses, `propagate` is 27% of its time, so watching only the cone takes about 8% off 3.25 seconds, where the loop without `carry` takes 2.3. What `carry` saves there is `attach` and `examine` (9.5% and 4.7% of the time without it); what it does not save is the propagation of a question from level 0, which is most of what a question costs, since a question is a unit at level 0 and the trail begins empty for every question: with `carry` it looks at 11.1 million clauses, without it 9.7 million. Nor do questions share what they imply: no two consecutive questions of the 109 on `nested-recursion` have the same guard, and 27 have a guard that is the guard before and one more condition (1 of 53 on `recursive-factorial`), so a guard supposed at a level of its own and kept would be shared by few. Not built. What is left of the cost of a question on these rows is its cone propagated from nothing, and what would take it out is a question that knows what an earlier one implied, which these guards, built again at every step, do not show.

**ck, 2026-12-12: restarts and search next.**

**Predicted: `minimize` again, with the first restart after 512.** What made `minimize` 2.25 times slower was the search with restarts after 32: with `-no restart` it was 113,346 regions on `dblclockfft_butterfly_ck1-p063` against 104,919 without it. With restarts after 512 the 30 times more regions should be gone, and what is left is what shorter clauses do for this loop. Predicted: on the 24 models `minimize` between 90% and 105% of the time without it, which misses its margin of 85% stated before; `anderson.3` again about 90%; the same answers. If it reaches 85%, it lands as a switch with its trace check. Stop: the run.

**`minimize` again: held, it misses.** With the first restart after 512, the 24 models take 81.9 seconds with `minimize` and 84.3 without, 97%, where 90% to 105% was predicted and 85% is the margin; the same answers. The 30 times more regions are gone; what is left is `anderson.3` 15% faster, `a16-p074` 28%, and `dblclockfft_butterfly_ck1-p063` 30% slower. It stays out.

**The search on `anderson.3`, a probe.** With the switches of the search turned off one at a time, the conflicts stay between 29,000 and 33,400 and the time between 9.4 and 10.7 seconds: `-no phase` 29,072, `-no restart` 33,369, `-no branch`, the first open variable instead of the most active one, 28,991 and the fastest, and `-no reduce` changes nothing, since `forget` is never reached. No rule of the estimate makes the factor of 2.4 to CaDiCaL's conflicts; it is not one rule of the search.

**Predicted: the HWMCC table with the heap made at the first split and restarts after 512.** At bound 50 and 60 seconds, `-no fork` answers at least 76 of 264 (72 now) and `fork` at least 38 (37); nothing answered before is lost; bad states at the depths of before. Stop: the run, about two hours.


**The HWMCC table with the heap made at the first split and restarts after 512: refuted by one model each way.** At bound 50 and 60 seconds, `-no fork` answers 75 of 264 (72 before), where at least 76 was predicted, and `fork` 40 (37), where at least 38. Four models are new in both modes, `Problem05_label42+token_ring.08`, `pc_sfifo_2+token_ring.13`, `pc_sfifo_3+token_ring.08`, and `transmitter.10`, all a bad state at depth 6. One is lost in both: `circular_pointer_top_w64_d8_e0`, a bad state at depth 11, which took 56 seconds before and now 79, with 6,778,299 regions against 7,140,005 but 2,796 million units of work against 1,930; the heap made at the first split alone leaves it at 7,140,005 regions and 58.8 seconds, so it is the restarts after 512. Every bad state found is at the depth of before.

**Predicted: the activity next to the variable in the heap, a repair.** A profile of `a16-p074`, `-no fork` at bound 50, 8.7 seconds: `propagate` 47%, `heap_down` 23%, `heap_up` 4%. A count: 8,771,207 variables leave the top of the heap, 38 for each of 230,559 splits, since a variable that is implied stays in the heap until it is at the top, and each goes down 14 levels, 126 million in all. A level compares the activities of two children and of the variable, each read from `variable_activities` by the number of the variable, which is where the heap does not keep them. With the activity of each variable of the heap kept next to it, in an array of the heap's own order, a level reads one array. It changes no region, no work, and nothing kept, so it is a repair and not a switch. Predicted: `heap_down` and `heap_up` together at most 15% of the cycles of `a16-p074`, its time at most 90%; the 24 models at most 95%; the same regions, work, and kept. Stop: if `a16-p074` is not 5% faster, it is not kept; two hours.

**The activity next to the variable in the heap: refuted by its stop criterion.** Built (local branch `heapkeys-lab`, commit `6618b48a`): every place of the heap has the activity of its variable next to it, which `bump` and the halving keep up. Regions, work, and kept are the same on all 24 models. `a16-p074` takes 4.14 seconds against 4.33, 96%, where at least 5% faster was the condition, and `heap_down` and `heap_up` are still 21% of its cycles, where at most 15% was predicted; the 24 models take 84.8 seconds against 85.7, 99%, where at most 95% was predicted. So what a level of the heap costs is not the activities read from elsewhere but the level itself, the position written for the variable that moves and the branch that is not foreseen; what would take it out is fewer pops, not cheaper ones. Not kept.

**Where the conflicts of `anderson.3` come from, a probe.** The 14 questions of `anderson.3` with `-no fork` as DIMACS files, each alone. bitr with `-sat` learns 31,840 clauses in 12.4 seconds. CaDiCaL 1.7.3 takes 17,403 conflicts by default and 16,296 with `--plain`, without preprocessing and inprocessing, so it is not the formula made smaller. With its search taken down to what bitr does, `--plain` and no rephasing, no chronological backtracking, no lucky phases, no minimizing or shrinking, it takes 9,889 with its queue of variables moved to the front when bumped, 13,064 with activities alone (`--stabilizeonly`), as bitr chooses, and 12,330 with activities and also without restarts, without reducing, and without bumping the reasons. bitr in the same way, `-no restart -no reduce`, learns 33,356. So with the same rules CaDiCaL needs 2.7 times fewer conflicts, and none of the rules turned off on either side makes the difference. Three differences in how bitr keeps activities, each a copy on its own: the variable of the highest number first among equal activities, as CaDiCaL takes it, 31,199; activities that do not become 0 when all are divided by 2^30, 31,840, the same, since it does not reorder; growth of 1/19 a conflict instead of 1/16, which is CaDiCaL's 0.95, 35,322. On the 13th question CaDiCaL so taken down learns 4,520 clauses of 183 literals on average, after 7,972 splits and 19.0 million literals propagated; bitr 15,593 of 162. What is left is not a rule with a name: the order in which literals are propagated, which conflict is found first, and the clause learned from it. The next count is what bitr propagates per conflict against CaDiCaL's 4,200.

**Predicted: `queue`, the variable bumped last first.** Two more counts. bitr assigns 82.9 million literals on the 13th question of `anderson.3` for 15,593 conflicts, 5,300 each, and CaDiCaL taken down 19.0 million for 4,520, 4,200 each, so it is not that bitr propagates more for a conflict. And CaDiCaL taken down as before and also without on-the-fly strengthening and eager subsumption takes 13,953 conflicts on the 14 questions with activities and 7,170 with its queue, in which a variable bumped moves to the front and a split takes the first open variable from a place in the queue that only moves back when a variable before it is opened again. With `queue`, a rule of the estimate in place of the activities of `branch`, a bump is a move to the front, opening a variable again is a comparison of two numbers, and there is no heap, which is 21% to 27% of the cycles of `a16-p074`. Predicted: the 14 questions at most 60% of the conflicts of today, 19,000 of 31,840, which a copy without the order of the bumped variables (CaDiCaL sorts them by their place in the queue) refutes first, at most 80% there or it is not built; with the switch, the 24 models with `-no fork` at bound 50 at most 80% of the time with `branch`, which is the margin, the same answers, and no row of the yardstick slower by more than a tenth. Stop: the copy's count; two days.

**`queue`: refuted by the copy, not built.** A copy of today's code with a queue in place of the heap: a bump moves the variable to the front, a split takes the first open variable from a place that moves back when a variable before it is opened again, and the queue is made at the first split, the variable of the highest number in front. Without the order of the bumped variables, the 14 questions of `anderson.3` take 15,992 conflicts, 50% of 31,840, and 7.7 seconds instead of 12.4, with the same answers; but on the 24 models it takes 9 times the time, and five of them, `a16-p074`, `-p126`, `-p152`, and `qspiflash` `-p063` and `-p112`, run out of 120 seconds, while `anderson.3`, `jm2006`, and `qspiflash_dualflexpress_divfive-p020` take a half to a quarter. With the bumped variables moved to the front in the order of their places in the queue, as CaDiCaL does it, the 14 questions take 29,262 conflicts, 92%, where at most 80% was the condition for building it; `a16-p074` still runs out of 120 seconds and `dblclockfft_butterfly_ck1-p171` takes 37.8 seconds against 6.2. So the half on `anderson.3` was an accident of the order, and the queue that halves CaDiCaL's conflicts does not halve bitr's: what makes the factor of 2.4 is in neither way of choosing a variable.

## Tried and taken out

- **The activity of each variable of the heap kept next to it** (commit `6618b48a` of the local branch `heapkeys-lab`, about 40 lines), a repair that changed no measure. A variable implied stays in the heap until it is at the top, so on `a16-p074` 38 variables leave the top for every split, each 14 levels down, and the heap was 27% of the cycles. With the activities in the heap's own order a level read one array; it took 4% off `a16-p074` and 1% off the 24 models, where 5% and 5% were stated, and the heap stayed at 21% of the cycles.

- **`minimize`, a learned literal implied by the others left out** (commit `1149cc91` of the local branch `minimize-lab`, about 100 lines). A literal of a lower level whose implying clause had no other literals than literals seen in the resolution and literals false at level 0 was left out of the clause learned, and the trace named the implying clause. It left out 44.5% of the literals learned on `anderson.3` and took 10% of its time, and made the 24 models 2.25 times slower, the search on `dblclockfft` and `a16` up to 30 times longer, for a reason not found yet.
- **`block`, a literal next to the clause in the watch list** (commit `079ef53d` of the local branch `block-lab`, about 40 lines). An entry of a watch list was the clause and the other literal it watched when it was attached, and a clause whose entry had a true literal was kept without being looked at. On `anderson.3` it halved the clauses looked at and saved no time: the search changed, with 5% more regions, and the entries of two words cost 4% to 6% where the clause was looked at anyway. Taken out by the stop criterion stated before it was built.
- **`choose`, a word that is a choice between a few constants** (commit `d6245ab` of the branch `RISC-R`, about 500 lines). A word could be known to be one of at most 4 constants, each with a literal that is true in the worlds in which the word is that constant; operations, reads, and writes went through the choice, a program counter that was a choice forked, paths were joined also where a register was one constant on one path and another on the other, and where the program counter or an address was known in no other way, the loop was asked for its values on the path. It was built to move the boundary of Theorem 4. Counts and bad states were the same with and without it, and 35 of the 36 models of the symbolic examples did not change at all. Where it joined more, it lost: in the nested recursion, paths at different depths of the recursion were joined and forked again where they return, 378 forks instead of 52 and 49 seconds instead of 2.5, and no better with 2 or with 8 constants to a choice. With `wait` as RISC-R it did not end, even on an example with two forks: after a join a register was used as an address that was not known to be a choice, and where it stopped being known was not found. The lesson is in the process now: the prediction that joining paths at different depths is overhead was there before the code, and a count of how often paths at one program counter differ only in registers would have cost an hour instead of a session. What was not tried is the other use of a choice, a path that does not fork where its program counter is one of a few.

- **`block`, a blocking literal per watch** (commit `2238001` of the branch `RISC-R`, about 60 lines, taken out by the next). Every entry of a watch list had next to it the other literal its clause watched when it was put there, and a clause whose blocker was true was not looked at. On the models of HWMCC'24 that bitr answers, 56% to 58% of the entries of watch lists are such clauses. It cut the work by 2.4 times and the time by 11% on `anderson.3` and 20% on its hardest formula, where 25% was predicted for both: the clauses it does not look at are the ones that were cheap to look at. What the loop's time on these models is, then, is not clauses looked at but what looking at one costs where it is not in the cache, and that was not counted.

- **`carry`, the formula of the loop one for the run** (commit `4213b54` of the local branch `carry-lab`, about 450 lines). A gate was a variable from the first question whose cone reached it, a question was a unit that the next question took out, and a learned clause kept the literals that were false only by its question, so it followed from the definitions of gates and was kept for every later question; off when counting and without `watch`. Three things made it correct and fair, each found on a model: without `watch` the clauses of the questions before were never looked at, and the yardstick had two wrong answers; with the variables decided in the order in which they first appeared, `minepump` with `fork` went 100,000 decisions deep without a conflict and ran out of stack, where in the order of the question's cone, which is the order without `carry`, it went 99; and with the whole run's formula propagated, `nested-recursion` took 8.5 seconds instead of 1.5, until a variable outside the question's cone was never implied, which is sound since its gate is a function of its children and every assignment of the cone extends to it, and the heap and the ledgers held only the cone. The 44% measured before was of the order in which variables first appeared, which on `anderson.3` was luck (1.7 seconds, and 13 in the order of the cone) and on `minepump` with `fork` cost 88 seconds. In the end: the 24 models 129 seconds without and 72 with, 55%, where at most half was predicted; `qspiflash`, `a16`, `jm2006`, and `minepump` 4 to 20 times faster, `dblclockfft` a tenth to a half; `anderson.3` 16% slower; the yardstick 4% slower in all, `recursive-factorial` with RISC-R 15%. What is left is `propagate`, half of the time on `dblclockfft` with `carry`: a variable of the cone has in its watch lists the clauses of every gate of the run that reads it, and visits them whether or not the gate is in the question. What would make the other half is a formula whose watches are of the question, and that is not carry any more but a formula per question that keeps its learned clauses, which is what CaDiCaL's assumptions do and what the 27% of the experiment of `-dimacs` measured.

## Open

1. `cancel` in the model checker, where today it only matters to the proof of identity: a translated program computes and uncomputes, and RISC-R takes 3.4 times the instructions and up to 18 times the time of RISC-U on the same example.
2. A path that goes on with a program counter that is one of a few constants, instead of forking. `choose`, below, had what that needs, and was taken out before it was tried.
3. Remembering across paths. Every question to the loop starts from an empty formula, and what the loop learned about a guard is forgotten when the path forks, though both sides have that guard in theirs.
4. Waiting for the right paths. `wait` waits for every path behind it for 64 instructions, whether or not that path can arrive, which is a gain where branches are short and a loss in loops and calls. What a path should wait for is a path that will be joined with it: one that comes from the same fork and is in the same call. And what keeps paths of a translated program apart. And paths that do not cost memory per step.
