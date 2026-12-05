# Using bitr, and its checks

The reference for `tools/bitr.c`: its commands, what its switches do beyond what `bitr.md` says of them, and the make targets that check it. `bitr.md` is the story, from the question to the rules to the techniques, and `bitr-notebook.md` what was measured.

## Commands

Bitr is one file, `tools/bitr.c`: a parser, a simulator, a bit blaster, the *reference*, which runs the simulator on every world and is the specification of every count, the loop on formulas, the bounded model checker, which is the loop on a model, and the identity check, that one model undoes another on all states. There is no other solver.

```
bitr model.btor2 [ -l binary ] [ -i file ] [ -k steps ] [ -p ]                          simulate
bitr model.btor2 [ -l binary ] -bmc steps [ -all ] [ -goals ] [ -lemmas ] [ -cut state value ] [ -w file ] [ -dimacs prefix limit ] [ -v ]   model check
bitr model.btor2 -identity inverse.btor2                                                check that one model undoes the other
bitr model.btor2 [ -l binary ] [ -k steps ] { -over state index bits | -fix state index value | -zero state } [ -v ]   count by the reference
bitr model.btor2 [ -l binary ] -bmc steps -count [ -ledger ] { -over ... | -fix ... | -zero ... }   count by the model checker, with the ledger of paths
bitr -cnf formula { -first | -count | -reference | -O0 | -O switch | -no switch | -trace file }   the loop on a formula
bitr -sat formula                                                                       the same, asking whether
```

`-O switch` and `-no switch` turn a switch on and off, for the model checker and the identity check as well: `fork`, `join`, `wait` of the paths; `fold`, `hash`, `cancel`, `ask` of the words; `loop`, and of the loop `propagate`, `pure`, `learn`, `reduce`, `watch`, `branch`, `phase`, `restart`, `jump`.

`join` is the sum rule from the parts to the whole: two paths that have the same value in every bit-vector state, such as the program counter, become one path whose worlds are the worlds of both, and whose array states are the arrays of the one path where its guard is true and of the other where it is not. Paths are not joined if that made a known word unknown: an element of a small array state, a register, that is a constant on one of them and something else on the other. Without that condition two paths at different depths of a recursion join, the stack pointer becomes a choice, and every access to memory after it a choice over the stack. `join` is on by default.

Without `wait`, every path takes a step in every round, so paths meet only if they are at the same instruction after the same number of instructions. With `wait`, a path does not take a step while a path is behind it, at a lower program counter, that has executed at most 64 instructions more than it has: the short side of a branch waits where the long side arrives, and the limit is what keeps it fair. A path that is joined from paths with different numbers of instructions has a case per number, and the count within a bound is the same with and without `wait`. `wait` is off by default.

**Lemmas.** A `constraint` takes the worlds that violate it out of a path, and says nothing. With `-lemmas` it is a lemma: the model checker asks, wherever it applies one, whether a world of the path violates it, prints the first such world, and says at the end how many lemmas hold in all worlds for the bound. That is asking whether and costs next to nothing where the ledger of paths, which says how many, costs a count. A run that stops at the first bad state has not looked at all worlds and says so.

**A cut.** With `-cut state value`, where the state, the program counter, has the value, the head of a loop, the model checker does three things. The first time a path is there it keeps the state. The second time it checks the lemmas, takes the words in which the state differs from the one it kept, the words that a pass writes, replaces them by words that are not known, supposes the lemmas, and goes on. A path that comes there after that has the lemmas checked and is at an end. At the end it says one of: a lemma does not hold when the loop is first at the cut; the lemmas are not kept by the loop, with the state that a pass began with; the lemmas allow a state from which a bad state is reached; paths are at the bound; or no bad state is reached however often the loop is passed. It gives up the cut, and says so, if a pass writes at an index that is not a constant, or a later pass writes a word that the first did not. One cut, and no counting with it.

**Counting by the model checker.** With `-count` and the open bits declared, the model checker counts the bad worlds instead of looking for one: on every path and in every step it asks the loop how many worlds of the path are in a bad state now, adds that, and goes on with the worlds that are in none, as the corollary of paths says. Worlds on paths that reach the bound are at the bound, and the answer is an interval, as the reference's is. The bound counts differently: `-bmc k` with `-count` is the reference with `-k` one less.

The model checker and the identity check ask the loop whether, with all switches on but `pure`. With all switches off (`-O0`) the loop is babysat with counts, and finds babysat's first world. Without `jump` the loop goes back one region at a time, which keeps the ledger a check, and a restart clears it. With `jump`, regions are looked at again, which whether allows and how many does not: the ledger is a report then, and the checker of traces is what holds the run to the rules. The trace is the run as a file, and `tests/bitr-trace.c` replays it trusting only the formula: an empty region must violate the clause named, a full one satisfy all clauses, and a learned clause must follow from the clauses the trace names for it: with its literals false, each of them in turn implies a literal, and the last is violated.

## Checks

| Target | Checks |
| --- | --- |
| `make sim` | bitr's simulator stops in rotor's model of every symbolic example, as RISC-U and as RISC-R, with the emulator's exit code after the emulator's number of instructions |
| `make bmc` | bitr finds the bug in every symbolic example, as RISC-U and as RISC-R, and the witness replays in mipster or riscr; every witness also with `wait` |
| `make cdcl` | the loop and babysat agree on `examples/sat` and on the formulas of model checking with at most 100 variables |
| `make identity` | the inverse RISC-R machine model undoes the forward model and the forward model the inverse, on all states |
| `make count` | the reference refuses an open state that is declared only in part, counts the inputs that `bitr -bmc -all` enumerates, the same number as RISC-U and as RISC-R, and the counts that the families of `examples/entropy` are built to have; the model checker with `-count` counts what the reference counts, and what the families are built to have at up to 128 open bits; the families at the larger sizes also without `join` and with `wait`; with `wait` the same counts on the symbolic examples, also within bounds that paths reach; on the symbolic examples and on `branch` the model checker keeps the ledger of paths (`-ledger`), which must account for all worlds |
| `make ledger` | on 23 formulas and every setting of the switches the ledger accounts for all worlds, or is a report where the loop jumps, the trace replays to the count, the counts are the reference's and the answers babysat's; wrong traces are refused, also one that names clauses a learned clause does not follow from |
| `make solver` | the 431 formulas that bitr generates when it model checks three examples, of up to 160,000 variables, are solved again from their files, and the checker of traces replays every run to its answer |
| `make example` | the running example of `bitr.md`: the reference counts 2 of 256, and bitr counts 2 as the baseline, then with each of the three kinds of technique added, with the and-gates, questions, and rows of the table under Techniques as rules there; it lists 77 and 167; a lemma that is true takes no world out, and for one that is wrong the ledger of paths shows the 128 worlds it takes out, of which the reference counts the rest; with `-lemmas` the one is said to hold and the other to be violated, by a world that violates it; the baseline runs on mipster; and without `fork` bitr finds a bad state of a binary that is reached while the program counter is known |
| `make words` | on two models of one operator each bitr finds the same bad inputs with and without `fold`, `hash`, and `cancel`, as many as the reference counts; on a model of a binary, with and without `hash`, with `ask`, and with `ask` instead of `fold`; without `fold` also on mipster, with and without `ask` |
| `make others` | on formulas that were not written for bitr, the tests of cadical, bitr says satisfiable where kissat and cadical do and counts what ganak counts; a table of what the three take, also on the hardest formulas of bitr's own model checker. Fetches and builds the others |
| `make goals` | the goals of a run that stops at a bound: on the running example after 2 steps the two halves of 128 worlds; on a symbolic example after 300 instructions as many worlds as the ledger of paths has open, each world printed is at the bound for the reference, and a world in no goal is not |
| `make cut` | a loop that no bound decides: with its lemma and a cut at its head bitr says that no bad state is reached however often the loop is passed; a lemma that does not hold at the head, one that a pass does not keep, and one that says too little are each said to be that; with words of 8 bits the reference counts no bad world; on mipster as well |
| `make measure` | the measure is of the run and not of the build: bitr compiled by gcc and by selfie prints the same three numbers on the running example with and without the loop, on a formula, and on a model of a binary; and on mipster, where every instruction is counted, a unit of work is between 200 and 2,000 instructions on all four |
| `make map` | not a check: the three numbers of the measure, regions, work, and kept, for every switch turned around, on the running example, on formulas, and on models of binaries, and per switch where it changes a number most; it fails if a switch changes an answer |
| `make yardstick` | not a check: a table of what bitr costs on a fixed set of formulas and models, by default and with each switch turned around; it fails if a switch changes an answer |

All but `others`, `map`, and `yardstick` are part of `make reversible`, and all tools also run on mipster.

