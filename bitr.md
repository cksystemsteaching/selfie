# bitr: model checking as counting

Bitr is a bounded model checker for BTOR2 models, written in C\* as one file, `tools/bitr.c`, on `selfie.h` and `tools/btor2.h`. It reads BTOR2 and nothing else; rotor writes the models, of RISC-U and of RISC-R binaries (`riscr.md`). Its only solver is the loop of this document.

The principle is that every question a model checker answers is a count, and that every technique for answering it is one of two things: a way to conclude something about a set of cases without splitting it, or a way to choose the split. The goal is a checker that is as simple as that sentence, in which every optimization is a switch that can be turned off, so that the unoptimized checker stays there as specification and as baseline.

## Worlds, counts, entropy

A model with n open bits has 2^n **worlds**, one per value of these bits. A question marks some of them, here the worlds in which a bad state is reached within k steps. Their number is the **count** of the question, and its binary logarithm the **entropy**: how much there is to find. A bug exists if the count is not zero, a proof is the count zero, a witness is one marked world, and "how many inputs reach the bug" is the count itself.

A **region** is a set of worlds given by fixing some bits; the others are its open bits. A region with f open bits has 2^f worlds, of which some number between 0 and 2^f are marked. Two quantities must not be confused: the open bits of a region, how much is not known, and its entropy, how much is there. A word of history that a translated program pushes is 64 open bits and no entropy at all, since the rest of the state determines it.

Counts are integers; the tool has no floating point and no probabilities. Every count is over a declared set of bits: an open bit that is neither counted over nor fixed is refused, since it would double the count without being asked to.

## The loop

A **bracket** of a region is two numbers, lo and hi, with the count of the region between them. It is *decided* if lo = hi. An **estimate** picks an open bit of an undecided region, and which half to take first.

```
count(region)
  (lo, hi) = bracket(region)
  if lo == hi
    return lo
  bit = estimate(region)
  return count(region, bit = 0) + count(region, bit = 1)
```

That is all of the checker. Search is the price of an undecided bracket.

## The theorem

Let F be a set of worlds over n bits and N(R) the number of worlds of F in a region R. A bracket is *sound* if lo ≤ N(R) ≤ hi for every region R it is asked about, and *complete at the bottom* if it is decided on every region with no open bit.

**Theorem 1 (the loop counts).** For every sound bracket that is complete at the bottom, and every estimate, the loop terminates on the region of all worlds after at most 2^n - 1 splits and returns N, the count of F. The bracket may depend on what the loop did before; the estimate may be anything.

*Proof.* By induction on the open bits of a region R. If the bracket is decided, lo = N(R) by soundness. Otherwise R has an open bit, by completeness at the bottom, and the two halves of R by that bit are disjoint, cover R, and have one open bit less, so N(R) = N(R0) + N(R1), and the loop returns the sum by induction. ∎

**Corollary (the ledger).** The regions in which the loop stops are a partition of all 2^n worlds. So the sizes of these regions sum to 2^n, whatever the bracket and the estimate: a conservation law that a machine checks on every run. A rule that makes a region smaller, as unit propagation does, is a split of which one half is decided empty, and enters that half.

**Corollary (whether).** If the question is only whether N > 0, the loop may stop at the first region with lo > 0, and its bracket may be weaker: it need only be right about zero, that is, never say hi = 0 for a region with a marked world, and say lo > 0 only for a region that has one. Rules of that kind, such as pure literals, are sound for whether and not for how many.

**Theorem 2 (what search costs).** The number of bracket calls of a run is 2u + 1, where u is the number of undecided regions it meets, and its time is the sum of the costs of these calls. For a bracket that is a function of the region, and an estimate that is a function of the region: if a bracket B' is decided wherever a bracket B is, then the undecided regions of the run with B' are a subset of those of the run with B. With the exact bracket u = 0. With a bracket that is exact only about zero, a witness is found in at most n splits, each into a half that is known not to be empty.

*Proof.* A run is a binary tree whose inner nodes are the undecided regions: u inner nodes, u + 1 leaves, one call each. If both bracket and estimate are functions of the region, the tree of B' is the tree of B cut off at the regions on which B' is decided and B is not. The last claim is the self-reduction of satisfiability: ask which half is not empty, and go there. ∎

The theorem is honest about its condition. A stronger bracket never costs regions as long as the estimate stays the same function. Learned clauses make the bracket depend on the past, and activity makes the estimate depend on it; then Theorem 1 still holds and Theorem 2 does not, and measurements in `bitr-notebook.md` show runs getting longer with more switches on.

**Theorem 3 (reversible models conserve counts).** Let T be the step of a model on a finite set of states S, with the input a part of the state, I a set of initial states, and B a set of bad states. If T is a bijection, then for every k

- |T^k(I)| = |I|: the number of states that can be reached after k steps is the number of initial states, and
- |{ s in I : T^k(s) in B }| = |{ b in B : T^-k(b) in I }|: counting forward from the initial states and backward from the bad states gives the same number.

If T is only a function, |T^(k+1)(I)| ≤ |T^k(I)| ≤ |I|: the entropy of the set of reachable states never grows, and the difference log |I| - log |T^k(I)| is what k steps have erased.

*Proof.* A bijection maps a finite set onto a set of the same size, and s is in I with T^k(s) in B exactly if b = T^k(s) is in B with T^-k(b) in I. A function maps a set onto a set that is no larger. ∎

RISC-R's step is a bijection on the states that satisfy the constraints of rotor's model, proven by bitr for all states (`make identity`), but for `exit`, which stops in place. RISC-U's step erases, and riscr's translation moves what it erases onto a history stack, which is what makes the translated step a bijection: the history is the erased entropy, kept.

### Direction: the loop on a model

A formula is a relation: constraints without an order, and a region of it can turn out to be empty by following them. A model is a function. Its step maps a state to the next state, and its open bits are bits of the initial state, so the state after any number of steps is a function of the world. That is the one difference in principle between solving a formula and exploring a model, and everything a path-by-path checker does rests on it: following a model forward is evaluation, which neither splits a region nor empties it. Only a condition on the state does: a bad state, a constraint, the bound, and where the estimate wants it, a choice of the next state.

Let T be the step, s_t(w) = T^t(s_0(w)) the state of world w after t steps, B the bad states, C the states that satisfy the constraints, and k the bound. Every world is exactly one of four things: *bad*, if its run reaches a bad state within k steps without violating a constraint on the way; *constrained*, if it violates a constraint first; *halted*, if it reaches a state that the step does not change, without either; and *open* otherwise, when it is still running at the bound.

A **path** is a region given by a **guard**, any condition on the open bits, with a number of steps n(w) and a state for each of its worlds w, such that the state is s_n(w)(w) and the run of w was neither bad nor constrained before. A region of the loop, bits fixed, is a guard; a path of symbolic execution, branch conditions fixed, is a guard too, over bits that are derived. The **frontier** is a set of paths, and the **ledger of paths** a set of regions, each entered as bad, constrained, halted, or open.

```
explore(model)
  frontier = { the path of all worlds, in the initial state, after 0 steps }
  while the frontier is not empty
    path = estimate(frontier)
    enter the worlds of path that are at the bound as open, violate a constraint as constrained, are in a bad state as bad
    if the step does not change the state of path
      enter path as halted
    else
      evaluate the step on path, and split it where the estimate says so
    join paths of the frontier, where the bracket sees that they are one
```

**Theorem 4 (the loop on a model).** At every point of a run of explore, the guards of the paths in the frontier and the regions of the ledger of paths are a partition of all 2^n worlds, every path is a path as defined, and every world in the ledger is what it was entered as. So when the frontier is empty, the worlds entered as bad are exactly the bad worlds if none is open, and otherwise the count is between the bad and the bad plus the open; for every estimate, which path it picks and where it splits, and whatever is joined.

*Proof.* It holds at the start. Evaluation maps the state of every world of a path to its next state and adds one to its steps: the path stays a path with the same guard, since T is a function. That is where direction is used, and it is all that is used of it. A split by a condition c on the state gives two paths whose guards, the worlds of the path in which c holds and in which it does not, are disjoint and cover it. The worlds entered as open, constrained, and bad are what they are entered as by the definition of a path, and are taken out of the guard. If the step does not change the state of a path, its worlds stay forever in a state that is not bad and satisfies the constraints: halted. Two paths with disjoint guards are one path with the union as guard and, in each world, the steps and the state of the path the world came from. ∎

**Corollary (the ledger of paths).** The regions entered as bad, constrained, halted, and open sum to 2^n. Bitr checks that with `-ledger`, exactly, since the regions come from the ledger of the loop, and has no count if it fails; a join that drops the worlds of one of its paths still counts the bad worlds right and is caught by nothing else, which was tried. The check has a price that the count has not: the worlds that reach no bad state have to be counted as well, and they can be the harder count. `sum` with 8 bytes has 120 bad worlds of 2^64, counted in a tenth of a second, and the other 2^64 - 120 were not counted in five minutes. So the ledger of paths is asked for, where the ledger of the loop is always there.

**Corollary (one loop, with a boundary).** Explore does not say how the worlds of a guard that are in a bad state are entered, or whether a guard has a world at all. Those are questions about a formula, the guard and the condition as functions of the open bits, without direction, and Theorem 1 answers them. So there is one loop with a boundary in it: outside, a formula that is generated by evaluation, as far as the region at hand needs it, and split on conditions in the order of time; inside, a formula that is there as a whole and split on bits in any order. The count of a model is Theorem 4 with Theorem 1 as its bracket. Where the boundary is drawn is a choice of the estimate, and the known ways of checking a model are positions of it: split on every open bit before the first step and nothing is left inside (the reference, concrete simulation of every world); split wherever the next program counter is a choice, and control is outside and data inside (symbolic execution, which is what bitr does); never split, and everything is inside (bounded model checking by unrolling). And join is the inverse of split, which the loop on a formula has no use for as long as it goes depth first and has one region at a time; it is what state merging, visited states, the nodes of a decision diagram, and dynamic programming have in common: two regions with the same future are one.

The two knobs are the same two. A rule of the bracket concludes something about a path without splitting it, evaluation, the questions to the loop, `join`; a rule of the estimate chooses, which path takes a step, `wait`, and where a path is split.

None of this is new. Theorem 1 and 2 are the self-reducibility of satisfiability and counting as search (Davis, Logemann, Loveland; Bacchus, Dalmao, Pitassi 2003; Jerrum, Valiant, Vazirani 1986), Theorem 3 is that a permutation preserves cardinality, and Theorem 4 is that the path conditions of symbolic execution partition the inputs (King 1976), with merged states (Kuznetsov, Kinder, Bucur, Candea 2012). What bitr adds is that the statements are executable: one loop, the known solvers as settings of it, a ledger and a checker of traces that hold every run on a formula to Theorem 1, and a ledger of paths that holds a counting run on a model to Theorem 4 where it is asked for.

## Known techniques as settings

| Technique | Question | Bracket sees | Bracket remembers | Estimate splits first on |
| --- | --- | --- | --- | --- |
| Truth table (babysat) | any | a region with nothing open | nothing | the next bit |
| DPLL | whether | unit propagation | nothing | a bit |
| CDCL | whether | unit propagation | empty regions, generalized by resolution | the most active bit; gives up regions when it jumps back or restarts |
| Model counting | how many | unit propagation, independent parts | counts of parts | a bit that separates parts |
| Concrete simulation | whether | everything: nothing is open | nothing | never splits |
| Abstract interpretation | whether | a domain per word | nothing | never splits, and may stay undecided |
| BMC by unrolling | whether | unit propagation over all steps | empty regions | the most active bit, at any step |
| Symbolic execution | whether | execution where the pc is known | nothing across paths | the bits the pc depends on |
| State merging | whether | execution, and that two paths at one pc are one | nothing across paths | the bits the pc depends on, and which path goes first |
| Explicit-state model checking | whether | everything | the states visited | all bits of the state |

Two machines that do not exist frame the picture. A machine whose run can be set at its end as well as at its beginning (postselection) would have the exact bracket: n splits. A quantum computer holds all worlds and reads out one at random; Grover's search finds one of N marked worlds among 2^n in about the square root of 2^n / N runs forward and backward, which a reversible model allows as it is. Counting with postselection is exactly as hard as counting (Aaronson 2005). A solver simulates setting the end, and its search is what that costs on a machine that cannot.

## What is there

Bitr is one file, `tools/bitr.c`, in this order: a parser for the BTOR2 that rotor emits; loaders that put a binary and an input file into the initial state; a concrete simulator on the evaluator of `tools/btor2.h`; a bit-blaster into an and-inverter graph; the arithmetic of counts; the *reference*, which enumerates the declared bits of a model and runs the simulator on each world, the specification of every count; the loop, on formulas, with its bracket, its estimate, a ledger, a trace, and switches; a bounded model checker that follows a model path by path, forking where the next program counter is a choice between constants, and asks the loop whether a fork is feasible and a bad state reachable; and a proof that one model undoes another on all states, which asks the loop as well. There is no other solver.

```
bitr model.btor2 [ -l binary ] [ -i file ] [ -k steps ] [ -p ]                          simulate
bitr model.btor2 [ -l binary ] -bmc steps [ -all ] [ -w file ] [ -dimacs prefix limit ] [ -v ]   model check
bitr model.btor2 -identity inverse.btor2                                                prove that one model undoes the other
bitr model.btor2 [ -l binary ] [ -k steps ] { -over state index bits | -fix state index value | -zero state } [ -v ]   count by the reference
bitr model.btor2 [ -l binary ] -bmc steps -count [ -ledger ] { -over ... | -fix ... | -zero ... }   count by the model checker, with the ledger of paths
bitr -cnf formula { -first | -count | -reference | -O0 | -O switch | -no switch | -trace file }   the loop on a formula
bitr -sat formula                                                                       the same, asking whether
```

| Switch | Knob | Keeps | What it is |
| --- | --- | --- | --- |
| `propagate` | bracket | the count | a clause with one open literal and no true one makes a half empty |
| `pure` | bracket | zero or not | a literal whose negation occurs in no open clause; off when counting, and off unless asked for with `-O pure` |
| `learn` | bracket | the count | a clause from every region found empty, by resolution to the first unique implication point |
| `reduce` | bracket | the count | learned clauses of more than average glue are forgotten |
| `watch` | bracket | the count | a clause is looked at only when one of two literals it watches becomes false; without it every clause is looked at in every bracket |
| `branch` | estimate | the answer | split on the open variable that learned clauses name most |
| `phase` | estimate | the answer | first the half with the value the variable had last |
| `restart` | estimate | the answer | give up all open regions and begin again with what was learned; off when counting |
| `jump` | estimate | the answer | after an empty region, go back to the region in which the learned clause implies a literal, and bracket and split that region again; off when counting |

The switches above are of the loop, on formulas. Four more are of the words, what is concluded about a word of a model before a formula with it reaches the loop: three that the bit blaster sees in the structure of the model, and one, `ask`, that sees nothing and asks the loop. They are the bracket at the level of BTOR2 operators, and they keep the count:

| Switch | What it is | Without it |
| --- | --- | --- |
| `fold` | a constant is known to be one, so what follows from constants is not built: a conjunction with a constant, a sum of constants, a read at a constant address | a constant is bits of one input that only the loop knows to be false, and nothing is concluded from it while the formula is built |
| `hash` | a conjunction that was built before is not built again | every conjunction is a node of its own |
| `cancel` | what an operation and its inverse do is nothing: `(x + v) - v`, `(x ^ v) ^ v`, constants added in a row | sums, differences, and exclusive ors are built as they are |
| `ask` | the loop is asked whether a word is the same constant in all worlds: for a world, in which the word has a value, and for a world in which it has another; if there is none, the word is that constant from then on, on all paths. Off by default | a word is a constant only if `fold` sees it |

And two are of the paths, the regions of the loop on a model (Theorem 4): `join`, a rule of its bracket, and `wait`, a rule of its estimate. A fork is a split of a region, and `join` is its inverse: two paths that have the same value in every bit-vector state, such as the program counter, become one path whose worlds are the worlds of both, and whose array states are the arrays of the one path where its guard is true and of the other where it is not. The count is kept, since the guards of paths are disjoint and the guard of the joined path is their disjunction. Paths are not joined if that made a known word unknown: an element of a small array state, a register, that is a constant on one of them and something else on the other. Memory is not looked at. Without that condition two paths at different depths of a recursion join, the stack pointer becomes a choice, and every access to memory after it a choice over the stack: the nested recursion ran out of memory. `join` is on by default.

Without `wait`, every path takes a step in every round, so paths meet only if they are at the same instruction after the same number of instructions. With `wait`, a path does not take a step while a path is behind it, at a lower value of the first state that forked, the program counter, that has executed at most 64 instructions more than it has (`WAIT_STEPS`): the short side of a branch waits where the long side arrives. The limit is what keeps it fair. Without it a path that has returned from a call waits for all the paths that are still in a recursion at lower addresses, and the nested recursion did not find its bad state in five minutes. Paths then have steps of their own. A path that is joined from paths with different numbers of instructions has cases, a literal per number, of which exactly one is true in each of its worlds; the instructions of a witness are those of its case, and at the bound the worlds of the cases that reached it are open and the others go on, so that the count within a bound is the same with and without `wait`. `wait` is off by default.

**Counting by the model checker.** With `-count` and the open bits declared, the model checker does not look for a bad input, it counts them. On every path and in every step it asks the loop how many worlds of the path are in a bad state now, adds that, and goes on with the worlds that are in none. The worlds of different paths are disjoint, since a fork is a split, and so are the worlds of one path that reach a bad state in different steps; so the counts add up, which is Theorem 1 with paths and steps as regions and the loop as their bracket. The loop counts over the variables of a formula, of which the declared bits are the only ones that are open and all others are determined, and every declared bit that the formula does not mention doubles the count. Worlds on paths that reach the bound are open, and the answer is an interval, as the reference's is. The bound counts differently: `-bmc k` with `-count` is the reference with `-k` one less.

The model checker and the proof ask the loop whether, with all switches on but `pure`; `-O switch` and `-no switch` work for them too. With all switches off (`-O0`) the loop is babysat with counts, and finds babysat's first world. Without `jump` the loop goes back one region at a time, which keeps the ledger a check; a restart clears the ledger, so that the last run accounts for all worlds. A jump gives up the regions between a region found empty and the region it goes back to, without taking them out of the ledger, so with `jump` the ledger is a report, and the checker of traces is what holds the run to the theorem. With `watch` and the question whether, a region is full only when nothing is open, as in a CDCL solver; counting, a region is full as soon as every clause has a true literal, which the bracket finds by looking at all clauses once.

Two things about `watch` and `jump` in a loop that goes back one region at a time. A clause that was learned in one half of a region may imply a literal in the other half, or violate it, without any of its literals having become false since; so every region looks once, as a whole, at the clauses that are new to it (`examine`), and only then at watched clauses. And a jump must end in a region: if the level a learned clause asks for lies inside the suppositions that the first bracket made, by pure literals, there is no region to go back to, and the loop begins again instead. The first version gave up the second half of the region of all worlds there and said unsatisfiable; the checker of traces refused the trace. The trace is the run as a file, and `tests/bitr-trace.c` replays it trusting only the formula: an empty region must violate the clause named, a full one satisfy all clauses, and a learned clause must follow, by making its literals false and propagating to a conflict.

## Checks

| Target | Checks |
| --- | --- |
| `make sim` | bitr's simulator stops in rotor's model of every symbolic example, as RISC-U and as RISC-R, with the emulator's exit code after the emulator's number of instructions |
| `make bmc` | bitr finds the bug in every symbolic example, as RISC-U and as RISC-R, and the witness replays in mipster or riscr; every witness also with `wait` |
| `make cdcl` | the loop and babysat agree on `examples/sat` and on the formulas of model checking with at most 100 variables |
| `make identity` | the inverse RISC-R machine model undoes the forward model and the forward model the inverse, on all states |
| `make count` | the reference refuses an open state that is declared only in part, counts the inputs that `bitr -bmc -all` enumerates, the same number as RISC-U and as RISC-R, and the counts that the families of `examples/entropy` are built to have; the model checker with `-count` counts what the reference counts, and what the families are built to have at up to 128 open bits; the families at the larger sizes also without `join` and with `wait`; with `wait` the same counts on the symbolic examples, also within bounds that paths reach; on the symbolic examples and on `branch` the model checker keeps the ledger of paths (`-ledger`), which must account for all worlds |
| `make ledger` | on 23 formulas and every setting of the switches the ledger accounts for all worlds, or is a report where the loop jumps, the trace replays to the count, the counts are the reference's and the answers babysat's; wrong traces are refused |
| `make solver` | the 431 formulas that bitr generates when it model checks three examples, of up to 160,000 variables, are solved again from their files, and the checker of traces replays every run to its answer |
| `make words` | on two models of one operator each bitr finds the same bad inputs with and without `fold`, `hash`, and `cancel`, as many as the reference counts; on a model of a binary, with and without `hash`, with `ask`, and with `ask` instead of `fold`; without `fold` also on mipster, with and without `ask` |
| `make others` | on formulas that were not written for bitr, the tests of cadical, bitr says satisfiable where kissat and cadical do and counts what ganak counts; a table of what the three take, also on the hardest formulas of bitr's own model checker. Fetches and builds the others |
| `make yardstick` | not a check: a table of what bitr costs on a fixed set of formulas and models, by default and with each switch turned around; it fails if a switch changes an answer |

All but the last are part of `make reversible`, and all tools also run on mipster.

## Next

How the work goes on is in `CLAUDE.md`, under Process: a yardstick before the next optimization, a prediction and the cheapest experiment before a mechanism, and a switch stays only if it wins on the yardstick or makes a row of the table above real. What was measured, what was tried and taken out again, and what is open are in `bitr-notebook.md`.

The yardstick comes first: `make yardstick` runs bitr on a fixed set of formulas and models and writes, per instance and per switch, what it costs to turn the switch around. `make others` puts bitr next to solvers and formulas that were not written for it. What is missing is models that were not written for bitr, which it cannot read yet, and a model checker to compare with.

Deliberately not there: backward checking and cellfie. Bitr checked backward from a bad state with the inverse model, and lost to forward checking by orders of magnitude; that code, cellfie (a reversible cellular machine that runs RISC-R, with its layout compiler), bitr's product of two models, and the plans and measurements of both are in this repository at commit `62593875eecf` of the branch `RISC-R`.

## References

- Davis, Logemann, Loveland: A machine program for theorem-proving, 1962.
- Bacchus, Dalmao, Pitassi: Algorithms and complexity results for #SAT and Bayesian inference, FOCS 2003.
- Sang, Bacchus, Beame, Kautz, Pitassi: Combining component caching and clause learning for effective model counting, SAT 2004.
- Jerrum, Valiant, Vazirani: Random generation of combinatorial structures from a uniform distribution, 1986.
- Huang, Darwiche: DPLL with a trace, from SAT to knowledge compilation, IJCAI 2005.
- Aaronson: Quantum computing, postselection, and probabilistic polynomial-time, 2005.
- Bennett: Logical reversibility of computation, 1973.
- King: Symbolic execution and program testing, 1976.
- Kuznetsov, Kinder, Bucur, Candea: Efficient state merging in symbolic execution, PLDI 2012.

The references are from memory and are to be checked before they are cited elsewhere.
