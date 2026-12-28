# bitr: model checking as counting

Bitr is a bounded model checker for BTOR2 models, written in C\* as one file, `tools/bitr.c`, on `selfie.h` and `tools/btor2.h`. It reads BTOR2 and nothing else; rotor writes the models, of RISC-U and of RISC-R binaries (`riscr.md`).

Bitr answers one kind of question: in how many worlds, one per value of what is not known, does a model reach a bad state within a number of steps. Its answer comes with a proof, and the proof is all there is to bitr: a count is established by the three rules by which anything is counted, the parts of a whole add up, independent parts multiply, and what corresponds one to one is equally many, and a proof that is not finished has goals. A witness, a refutation, a count, an invariant, and what a run knows when it is stopped are all such partial proofs.

In its simplest form bitr runs the model on every world, and that form is there to be run, as specification and as baseline. Every known technique is a rule that proves the same count otherwise, by not doing something the baseline does: not unrolling what is not reached, not making bits of what is known, not looking at every world. Each is a switch that can be turned off, but for the cut of a loop, which needs a lemma to be given.

## The architecture

Four things, and how bitr is to be built around them. Not all of it is built; what is and what is not is said in "What bitr is" below.

1. **One object: a proof with goals.** A tree of claims about regions of worlds, each following from the claims below it by one of three rules of counting, sum, product, and bijection. Its leaves are justified, or they are goals. What bitr knows, what it is told, and what it hands on is this and nothing else. What finding it took is not in it.
2. **One operation that is trusted: running a world.** The model is a function, and the evaluator runs it on one world. Any claim about a region can be checked by running every world in it. That takes as long as there are worlds, and it is what every rule means. On the running example it is 256 runs, so there every proof can be checked by the simplest checker there is. Cheaper checks stand in for it where there are any: adding up the sizes of regions, the ledger, and replaying a claim that names what it follows from.
3. **One loop: take a goal, use a rule, write down the claims.** The reference, the truth table, the loop on a formula, and the model checker are this loop with more or fewer rules to use.
4. **A known technique is a rule.** It enters with the rule of counting it is a use of, with what justifies its claims, with a check that is cheaper than running all worlds if there is one, with a switch, and with what it does on the running example.

The baseline is the loop with two rules: split a region by its next bit until it is one world, and run that. Every technique is one rule more, and they are taught in this order:

| | what is added | where below |
| --- | --- | --- |
| 1 | a model is a function, a world, running it | The running example |
| 2 | counting by running every world | The baseline |
| 3 | sum: regions, and running a region as one | Three rules of counting |
| 4 | deciding a region: truth table, unit propagation, learning | Working on goals; Techniques as rules |
| 5 | whether and how many: or and plus | Three rules of counting |
| 6 | time: paths, fork, join | The rules on a model |
| 7 | what is equal on a region: `fold`, `hash` | The rules on a model; Techniques as rules |
| 8 | product and bijection: what is independent, what is reversible, what is symmetric | Three rules of counting |
| 9 | lemmas and induction: from a bound to all bounds | The rules on a model, a cut |
| 10 | advice, checking, and what is trusted | What bitr is |

## The running example

A machine with a program counter `pc`, a sum `s`, and an open byte `x`, which is what is not known:

```
0: s = x; if x >= 128 goto 1 else goto 2
1: s = s + s; goto 3
2: s = s + 1; goto 3
3: halt
```

It is *bad* if it halts with `s == 78`. As a model, `tests/bitr-example.btor2`, it is three states, `x` without an initial value, `s` and `pc` beginning at zero, and for each the next value as a function of the three:

```
pc' = if pc == 0 then (if x >= 128 then 1 else 2) else 3
s'  = if pc == 0 then x else if pc == 1 then s + s else if pc == 2 then s + 1 else s
x'  = x
bad = pc == 3 and s == 78
```

There are 256 worlds, one per value of `x`, and the question is in how many of them a bad state is reached. The answer is 2: `x = 77` by way of 2, since 77 + 1 = 78, and `x = 167` by way of 1, since twice 167 is 334, which is 78 in a byte. `make example` has bitr find these two in every way this document describes.

## The baseline: run every world

The simplest proof of a count has a leaf per world: split the region of all worlds by its next bit until a region is one world, and run that world. The **reference** does exactly this with the evaluator, 256 runs on the example, and is the specification of every count. It is the one part of bitr that is trusted.

Every technique works on regions and not on worlds, and for that the model has to be something that can be run on a region as one. So the baseline has a second form, which does the same on a formula: unroll, blast, count.

**Unroll.** The state after a step is a function of the state before, so the state after t steps is a function of `x` alone. Writing that function out, step by step, is unrolling:

```
after 0 steps: pc = 0                       s = 0
after 1 step:  pc = if x >= 128 then 1 else 2    s = x
after 2 steps: pc = 3                       s = if x >= 128 then x + x else x + 1
after 3 steps: pc = 3                       s = if x >= 128 then x + x else x + 1
```

and the question is one formula over `x`: is the machine bad after 0, 1, 2, or 3 steps.

**Blast.** A byte is eight bits, and every operator on bytes is a circuit of and-gates and inverters on bits: an addition is eight full adders, a comparison a chain, a choice a multiplexer per bit. Blasted, the formula is a circuit with eight inputs, the bits of `x`.

**Count.** A truth table: for each of the 256 values of the inputs, compute the circuit, gate by gate in the order in which it was built, and count the rows in which it is true.

That is running every world again, on the circuit, and it is all of bitr, logically. Run that way (`-no fork -no loop -no fold -no hash -no cancel`), the example is 851 and-gates and 1,027 rows of truth tables, a table for every question that is asked, and the count is 2.

One thing in it is not arbitrary. The table is over the *inputs* of the circuit, and everything else is computed from them. A circuit has a **direction**, from inputs to outputs, which the same formula written as a set of clauses has not: there every gate is a variable like any other, the example has hundreds of them, and a truth table over all of them has more rows than there are atoms. The baseline is feasible at all only because it knows which bits are open. Direction is kept explicit throughout.

The baseline does not get far. On rotor's model of a RISC-U binary with 4KB of memory, five steps are 3 million and-gates, and ten steps have no answer in a minute: every access to memory at an address that is not known is a choice over all of memory. The program of that model reaches its bad state after 77 steps. Bitr with everything on takes 0.04 seconds for it.

## Worlds, counts, entropy

A model with n open bits has 2^n **worlds**, one per value of these bits. A question marks some of them, here the worlds in which a bad state is reached within k steps. Their number is the **count** of the question, and its binary logarithm the **entropy**: how much there is to find. A bug exists if the count is not zero, safety is the count zero, a witness is one marked world, and "how many inputs reach the bug" is the count itself.

A **region** is a set of worlds given by a condition on the open bits, its **guard**. Fixing some bits is the simplest guard, and the conditions of the branches a run has taken are another. Two quantities must not be confused: the open bits of a region, how much is not known, and its entropy, how much is there. A word of history that a translated program pushes is 64 open bits and no entropy at all, since the rest of the state determines it.

Counts are integers; the tool has no floating point and no probabilities. Every count is over a declared set of bits: an open bit that is neither counted over nor fixed is refused, since it would double the count without being asked to.

## Three rules of counting

Let N(R) be the number of marked worlds in a region R, and N the count, of all worlds. A **claim** is a region with two numbers, lo ≤ N(R) ≤ hi. It is *true* if that holds and *decided* if lo = hi. Every region has the *trivial* claim, 0 and its size.

How many there are of something is found in three ways, and bitr has no fourth.

**Theorem 1 (sum).** If the regions R1, ..., Rm are disjoint and cover R, then N(R) = N(R1) + ... + N(Rm). So true claims about the parts add up to a true claim about R.

**Theorem 2 (product).** If the open bits of R are two sets X and Y, its guard is a condition on X and a condition on Y, and a world of R is marked exactly if its X part is marked by a question about X alone and its Y part by one about Y alone, then N(R) = N(X) * N(Y). So true claims about the two parts multiply to a true claim about R. A part that the question does not mention at all has its size as its count.

**Theorem 3 (bijection).** If f maps a region R one to one onto a region R', of the same or of another question, and marked worlds to marked worlds and unmarked to unmarked, then N(R) = N(R'). So a true claim about one is a true claim about the other. If f is only one to one into R' and maps marked to marked, N(R) ≤ N(R').

*Proofs.* What it is to count: a set that is a disjoint union, a set of pairs, and a set in one to one correspondence with another. ∎

The rules are about sets of worlds, and a count is one way of measuring a set. Another is **whether** it has a member at all, and for that the same three rules hold with *or* for plus and *and* for times: a region has a marked world if one of its parts has, and a product if both parts have. Asking whether is what a satisfiability solver and a bounded model checker do, and it is bitr measuring less. One thing is different. Or does not mind if something is said twice, and plus does: for whether, the parts of a region need only cover it, and for how many they must be disjoint. Bitr counts, since that is the cheapest measure in which nothing may be said twice, and so the one in which a machine can check by adding up that nothing was.

A **proof** of a claim is a tree of claims in which every claim follows from the claims below it by one of the three rules, and every leaf is justified without a rule: a region of one world by running it, a region of a formula by a clause that it violates or by all clauses being true in it, and the trivial claim by nothing. A leaf that is not decided is a **goal**. A proof with goals is a **partial proof**, and the difference hi - lo of the claim it proves is its **gap**: how much the goals leave undecided.

On the example, three partial proofs of a claim about all 256 worlds, each by the sum rule, with a smaller gap from one to the next:

```
all 256 worlds: 0 to 256, a goal                                          gap 256
x >= 128: 0 to 128, a goal    x < 128: 0 to 128, a goal                   gap 256
x = 167: 1    x = 77: 1    the other worlds of each half: 0               gap 0
```

The last has no goal and proves that the count is 2. A proof of zero is what is called a proof elsewhere, of unsatisfiability or of safety; a leaf of one world that is marked is a witness; and a count is the general case, of which both are ends.

**Corollary (a proof is as good as its leaves).** The claim that a partial proof proves is true if its leaves are, whatever its goals turn out to be.

**Corollary (the ledger).** Where the sum rule is used, the sizes of the parts add up to the size of the region. That is a conservation law that a machine checks on every run, and it is what catches a checker that loses or doubles worlds.

**Corollary (whether).** If the question is only whether N > 0, one leaf with lo > 0 answers it, and two things are allowed that counting forbids, both by or. A region may be looked at again, which is what going back further than one region and beginning again do. And a part may be left out if it has a marked world only if another part has one: a literal that occurs only in one polarity maps the marked worlds of the half in which it is false one to one into those of the other half, so by the bijection, as a bound, the other half decides.

**Corollary (a lemma).** A statement about the model that is to hold in all worlds, an invariant, is a use of the sum rule: the worlds that violate it are one part, the others the other, and the first part is claimed to be empty as a set. If the lemma is wrong, that part is not empty, the sum is still a sum, and the ledger shows the size of what the lemma took out. In BTOR2 a lemma is a `constraint`; the ledger of paths below enters the worlds that violate it, and `-lemmas` says whether there is one, and prints it. On the example, "at 1, x is at least 128" takes out no world, and "at 3, the sum is at least x" takes out 128, among them 167: 1 bad, 127 halted, 128 constrained, all 256 worlds (`make example`).

## Working on goals

A partial proof is **refined** by replacing a goal by a partial proof of a claim about its region that is no wider. Two procedures are all that it needs. A **bracket** is given a region and returns a claim about it without splitting it: it is the rules that close a goal at once. An **estimate** picks a goal and how to split it, here by an open bit and which half to take first.

```
count(region)
  (lo, hi) = bracket(region)
  if lo == hi
    return lo
  bit = estimate(region)
  return count(region, bit = 0) + count(region, bit = 1)
```

This is **the loop**: the sum rule, again and again. A truth table is the loop with a bracket that is decided only where nothing is open, and an estimate that takes the inputs in order. Search is the price of a bracket that is not decided.

A bracket is *sound* if its claims are true, and *complete at the bottom* if it is decided on every region of one world; running that world decides it.

**Theorem 4 (working on goals ends in a proof, and what it costs).** For every sound bracket that is complete at the bottom, and every estimate:

- what the loop holds at every moment is a partial proof with true leaves, and the number of worlds in its goals never grows;
- after at most 2^n - 1 splits it has no goal, so the loop returns N; the bracket may depend on what the loop did before, and the estimate may be anything;
- the number of bracket calls is 2u + 1, where u is the number of goals that the loop splits, and its time is the sum of the costs of these calls;
- if bracket and estimate are functions of the region, and a bracket B' is decided wherever a bracket B is, then the goals that the run with B' splits are a subset of those of the run with B. With the exact bracket u = 0. With a bracket that is exact only about zero, a witness is found in at most n splits, each into a half that is known not to be empty.

*Proof.* A split is the sum rule on a goal and its two halves by a bit, which have one open bit less; with true claims on both, the leaves stay true, and no world is in a goal that was not in one before. By induction on the open bits, a region is decided at the latest when none is open. A run is a binary tree whose inner nodes are the goals that were split: u inner nodes, u + 1 leaves, one call each. If both bracket and estimate are functions of the region, the tree of B' is the tree of B cut off at the regions on which B' is decided and B is not. The last claim is the self-reduction of satisfiability: ask which half is not empty, and go there. ∎

The theorem is honest about its last condition. A stronger bracket never costs splits as long as the estimate stays the same function. Learned clauses make the bracket depend on the past, and activity makes the estimate depend on it; then the first three statements still hold and the fourth does not, and measurements in `bitr-notebook.md` show runs getting longer with more switches on. The product and the bijection are not in the loop as it is written here; where they apply they close a goal that the sum rule would have to split.

**Corollary (any time).** A run that is stopped has a partial proof with true leaves: a number of worlds found, a number that may still be, and the goals in which they are. A bound on steps is one way of stopping, and its answer is an interval for that reason.

**Corollary (advice).** Since the estimate may be anything, a partial proof from outside changes what a run costs and not what it returns, as long as each of its leaves is checked before it is used in a claim. Every switch of bitr is advice that is built in.

**Corollary (forgetting).** A proof of a claim may be replaced by the claim. The gap stays; what is given up is the proof, so the claim can be checked again only by the work that made it. Forgetting learned clauses and joining paths are that, within a run.

**A claim has a status.** It is *justified* if it is a leaf that replays, the world when it is run, the clause in its region, or follows by a rule from claims that are; *guessed* if it is neither; and *refuted* once work on it has found it false, when the claim that was found takes its place. A guessed claim says where to look first and never enters a bound. So an answer is two intervals, what is justified, and what holds if the guesses do, and the work is done when they are the same and there is no goal.

**There are two operations.** To **check** is to replay the leaves and the rules: no search, and the part that is trusted, as the reference is. A claim that fails becomes guessed, not false. To **refine** is to work on goals and guesses within a budget. Without a budget, refining ends in a proof; with none at all, it is checking. What comes back is a partial proof again, with its goals and how large they are, which is what whoever guesses next needs. What finding it took is not in it: a proof is about the question, and can be checked against the model, and what it cost is about a run, and is in the measure.

## The rules on a model

A formula as clauses is a relation: constraints without an order. A model is a function. Its step maps a state to the next state, and its open bits are bits of the initial state, so the state after any number of steps is a function of the world. Following a model forward is evaluation, which neither splits a region nor empties it; only a condition on the state does. Let C be the unrolled model, the circuit over the open bits that is true in the worlds in which a bad state is reached within the bound.

**Corollary of the bijection (equals on a region).** If a circuit C' has the value of C in every world of a region R, a claim about the worlds of R in which C' is true is a claim about N(R): the map is the identity, and only the question is another. So in a proof every region may have a circuit of its own, which need agree with C on that region only.

It is one line, and with the sum rule, which gives it regions, everything that bitr does not do rests on it.

- **Not making bits.** A circuit that is equal to C in all worlds may replace it: one in which a gate with a constant input is not built, a gate that was built is not built again, an operation and its inverse are nothing. And on a region, a word that has one value in all worlds of the region may be replaced by that value, there.
- **Not looking at every world.** On a region whose guard decides C, true in all its worlds or false in all, the claim is the size of the region or zero.
- **Not unrolling.** On a region in which a run has taken one branch, the other branch is not part of the circuit. That is the corollary of paths below.

**Corollary of the product (what a question does not reach).** A question about a circuit that does not depend on some of the declared bits is a product with those bits, whose count is their number of values. Bitr counts over the bits that the circuit of a question reaches and multiplies by the others. Where one formula serves many questions, a question reaches the gates below it and the bits of the lemmas that it may use. Once these are decided and no clause is violated, the region is not empty: any values of the other bits, with their gates computed from them, make a world of it, so the loop decides and implies nothing else (`reach`). That is the product as far as bitr has it: two parts of a question that depend on different bits, such as two branches on different input bytes, are not taken apart. On the models bitr is measured on nothing asks for more: where a question falls into parts, the parts are single bits or settled without a split, which unit propagation does (`bitr-notebook.md`).

**Corollary of the bijection (reversible models conserve counts).** Let T be the step of a model on a finite set of states S, with the input a part of the state, I a set of initial states, and B a set of bad states. If T is a bijection, then for every k

- |T^k(I)| = |I|: the number of states that can be reached after k steps is the number of initial states, and
- |{ s in I : T^k(s) in B }| = |{ b in B : T^-k(b) in I }|: counting forward from the initial states and backward from the bad states gives the same number.

If T is only a function, |T^(k+1)(I)| ≤ |T^k(I)| ≤ |I|: the entropy of the set of reachable states never grows, and the difference log |I| - log |T^k(I)| is what k steps have erased. A claim about states after k steps is then a claim about worlds only as a bound.

RISC-R's step is a bijection on the states that satisfy the constraints of rotor's model, proven by bitr for all states (`make identity`), but for `exit`, which stops in place. RISC-U's step erases, and riscr's translation moves what it erases onto a history stack, which is what makes the translated step a bijection: the history is the erased entropy, kept. A symmetry of a formula, a permutation of its bits that maps it to itself, and a part of a question that was counted before under other names are the other bijections that are known to carry claims; bitr uses neither.

**Corollary of the bijection, as a bound (a cut).** Let H be a set of states, such as those at the head of a loop, and L a lemma. If L holds in the state in which a run is first in H, and if from every state of H in which L holds a run that comes to H again is in a state in which L holds, then L holds whenever a run is in H. If moreover no bad state is reached from a state of H in which L holds before the run is in H again, none is reached from H at all, however often the run comes back. The states of H in which L holds are more than a run reaches, and the map from the worlds into them is not onto: a claim about them bounds the count from above, and above is all that is needed where the bound is zero.

*Proof.* By induction on the number of times a run has been in H. ∎

That is how a checker that knows bounds says something for all bounds. With `-cut`, a path that comes to the head of a loop for the second time goes on with the words that the pass before wrote replaced by words that are not known, and with the lemmas, the constraints of the model, supposed; a path that comes there once more is at an end, with the lemmas checked. A bad state found after the cut is reached from a state that the lemmas allow, and is no witness. On `tests/bitr-loop.btor2`, a loop of up to 2^32 passes, a run to a bound of 300 leaves a path at the bound; with the lemma that `a` is twice `i` and `i` at most `n`, and a cut at its head, no bad state is reached however often the loop is passed (`make cut`). With more than one cut, as for a loop in a loop, H is all of them, and what is needed is a cut on every way around: on `tests/bitr-loops.btor2` a cut at the head of the outer loop alone leaves the inner one to be unrolled, and a cut at each head, or at the inner head alone, proves it. A loop that writes through an index it changes has no such cut: the words that a pass writes must be the same in every pass. Where a loop is, which words a pass writes, and which it reads that are not known, bitr says with `-loops`, in the names of the model; on rotor's model of a loop of up to 2^64 passes the lemma is written from that report alone, and the cut proves it (`make cut-binary`).

**Corollary of the cut (induction over steps).** Let k be at least 1. If no run from an initial state is in a bad state after fewer than k steps, and if from no state at all, reachable or not, a run is in no bad state for k steps and in one after the k-th, with the constraints holding all along, then no run from an initial state is ever in a bad state.

*Proof.* Suppose one is, and let n be the least number of steps after which it is. By the first claim n is at least k. The state after n - k steps then begins a run that is in no bad state for k steps and in one after the k-th, which the second claim excludes. ∎

**Corollary (lemmas by the number of steps).** Let F_0, ..., F_k be sets of states such that every initial state is in F_0, each set is contained in the next, no state in any of them is bad, and a step from a state of F_i, with the constraints holding, ends in F_(i+1). Then no run is in a bad state after at most k steps. If moreover F_i = F_(i+1) for some i < k, no run ever is.

*Proof.* By induction on n, the state after n ≤ k steps is in F_n, which has no bad state. If F_i = F_(i+1), a step from F_i ends in F_i, so every state after i steps or more is in F_i. ∎

The sets can be found. Each is given by lemmas, and a lemma excludes the states that have certain values in a few elements. An element is a bit of the state, or a condition on the state: any gate over the state is a fact about it, with a value after the step that is a gate as well, and nothing in the proof asks for more. Bitr takes the comparisons of words in the model that depend on the state only, and whether two words of the state are equal if the model brings them together, by giving one to the other, comparing them, adding them, or choosing between them (`conditions`). If a state of the last set is bad, or leads to a bad one, bitr asks whether a step leads to it from the set before. If none does, the elements that the answer needed are a lemma, which excludes more states than the one it was found for. If one does, that state is to be excluded first, one set earlier, and if it is an initial one, there is a run to a bad state. No lemma has to be given, and the lemmas of a proof can be checked by anyone who can take one step.

**Time.** Let s_t(w) be the state of world w after t steps and k the bound. Every world is exactly one of four things: *bad*, if its run reaches a bad state within k steps without violating a constraint on the way or there; *constrained*, if it violates a constraint first; *halted*, if it reaches a state that the step does not change, without either; and *at the bound* otherwise, when it is still running after k steps, which bitr prints as open. A **path** is a region with a number of steps n(w) and a state for each of its worlds w, such that the state is s_n(w)(w) and the run of w was neither bad nor constrained before: a goal together with the model unrolled on it as far as it went. The **frontier** is the set of paths, and the **ledger of paths** the regions that were taken out of them, each entered as bad, constrained, halted, or at the bound.

```
explore(model)
  frontier = { the path of all worlds, in the initial state, after 0 steps }
  while the frontier is not empty
    path = estimate(frontier)
    enter the worlds of path that have reached the bound as at the bound, that violate a constraint as constrained, that are in a bad state as bad
    if the step does not change the state of path
      enter path as halted
    else
      evaluate the step on path, and split it where the estimate says so
    join paths of the frontier, where the bracket sees that they are one
```

**Corollary (paths).** At every point of a run of explore, the frontier and the ledger of paths are a partial proof by the sum rule with true leaves: a region entered as bad is claimed full, one entered as constrained or halted empty, and one at the bound, or still in the frontier, is a goal. Every path is a path as defined. So when the frontier is empty, the worlds entered as bad are exactly the bad worlds if none is at the bound, and otherwise the count is between the bad and the bad plus those at the bound; for every estimate, which path it picks and where it splits, and whatever is joined.

*Proof.* It holds at the start, which is the trivial claim. Evaluation maps the state of every world of a path to its next state and adds one to its steps: the path stays a path with the same guard, since T is a function, and what is asked of it is equal on its region to what was asked before. That is where direction is used, and it is all that is used of it. A split by a condition c on the state gives two paths whose guards, the worlds of the path in which c holds and in which it does not, are disjoint and cover it: the sum rule. The worlds entered are what they are entered as by the definition of a path, and are taken out of the guard: the sum rule again. If the step does not change the state of a path, its worlds stay forever in a state that is not bad and satisfies the constraints: halted. Two paths with disjoint guards are one path with the union as guard and, in each world, the steps and the state of the path the world came from: the sum rule from the parts to the whole. ∎

In the example the frontier is one path for one step, on which `pc` is 0 and nothing is asked. Then the next `pc` is a choice between 1 and 2, and the path is split by `x >= 128` into two paths of 128 worlds each, the second partial proof above. On the one `pc` is 1 and then 3, and `s` is `x + x`; on the other `pc` is 2 and then 3, and `s` is `x + 1`. Each has one world that is bad, and its other 127 halt. No path ever computed what the other does: on its region the unrolled model is equal to something smaller.

**Corollary (the ledger of paths).** The regions entered as bad, constrained, halted, and at the bound sum to 2^n. Bitr checks that with `-ledger`, exactly, since the regions come from the ledger of the loop, and has no count if it fails; a join that drops the worlds of one of its paths still counts the bad worlds right and is caught by nothing else, which was tried. The check has a price that the count has not: the worlds that reach no bad state have to be counted as well, and they can be the harder count. `sum` with 8 bytes has 120 bad worlds of 2^64, counted in a tenth of a second, and the other 2^64 - 120 were not counted in five minutes. So the ledger of paths is asked for, where the ledger of the loop is always there.

**Corollary (one loop, with a boundary).** Explore does not say how the worlds of a guard that are in a bad state are counted, or whether a guard has a world at all. Those are questions about a formula, without direction, and the loop answers them. So there is one loop with a boundary in it: outside, a circuit that is generated by evaluation, as far as the goal at hand needs it, and split on conditions in the order of time; inside, a formula that is there as a whole and split on bits in any order. Where the boundary is drawn is a choice of the estimate, and the known ways of checking a model are positions of it: split on every open bit before the first step and nothing is left inside (the reference, concrete simulation of every world); split wherever the next program counter is a choice, and control is outside and data inside (symbolic execution, which is what bitr does); never split, and everything is inside (bounded model checking by unrolling, which is `-no fork`). And join is the sum rule from the parts to the whole: it is what state merging, visited states, the nodes of a decision diagram, and dynamic programming have in common, two regions with the same future are one.

## Techniques as rules

Every technique of bitr is a use of one of the three rules and avoids one of the three things the baseline does: unrolling, making bits, looking at every world. All are switches but the cut, which does not unroll a loop and needs a lemma for it. On the running example, turned on one kind after the other, with all 256 worlds accounted for (`-ledger`):

| | and-gates | questions | rows, or splits of the loop | leaves of the proof | regions | work | kept |
| --- | --- | --- | --- | --- | --- | --- | --- |
| running every world, the reference | | | | 256 | | | |
| the baseline: unroll, blast, count | 851 | 7 | 1,027 rows | 1,028 | 1,031 | 441,161 | 1,972 |
| not making bits of what is known (`fold`, `hash`, `cancel`) | 73 | 3 | 513 rows | 515 | 516 | 42,677 | 261 |
| and not unrolling what is not reached (`fork`) | 42 | 8 | 1,157 rows | 1,159 | 1,162 | 33,383 | 181 |
| and not looking at every world (`loop`) | 42 | 8 | 146 splits | 905 | 291 | 16,493 | 533 |
| and no bits for the inside of a choice (`choice`) | 42 | 8 | 146 splits | 590 | 291 | 11,235 | 435 |

A leaf is a path taking a step in which nothing is asked, a row of a truth table, or a region that a rule of the loop disposes of; regions, work, and kept are the measure, below. The example is honest about itself. A technique does not always make the proof shorter: the baseline has four times the leaves of running every world, since every question is a table of its own; forking makes the circuit smaller and the questions more; and a proof by the loop has more leaves than there are worlds, since its regions are over all gates and every literal that a clause implies is a region disposed of. What is short about it is the splits. Forking pays where there is memory.

### Sum, on a model: not unrolling

`fork`: where the next value of a state is a choice between constants, the path is split, one path per constant, and each goes on with a state it knows; without it there is one path, and the model is unrolled as it is. `join` and `wait`, which is off by default, are the rule from the parts to the whole; `bitr-manual.md` says when paths are joined and when one waits.

### Product, on a model: not making bits that nothing reads

`cone`: two worlds that differ only in a state that no bad state and no constraint depends on, after any number of steps, are bad after the same steps. So such a state is a factor of its own, and is not stepped; without it every state is. A question has the same rule for its gates, and there it is always on.

### Bijection, by the identity: not making bits

| Switch | What it is | Without it |
| --- | --- | --- |
| `fold` | a constant is known to be one, so what follows from constants is not built: a conjunction with a constant, a sum of constants, a read at a constant address | a constant is bits of one input that only the loop knows to be false, and nothing is concluded from it while the formula is built |
| `hash` | a conjunction that was built before is not built again | every conjunction is a node of its own |
| `cancel` | what an operation and its inverse do is nothing: `(x + v) - v`, `(x ^ v) ^ v`, constants added in a row | sums, differences, and exclusive ors are built as they are |
| `ask` | the loop is asked whether a word is the same constant in all worlds: for a world, in which the word has a value, and for a world in which it has another; if there is none, the word is that constant from then on, on all paths. Off by default | a word is a constant only if `fold` sees it |
| `choice` | a choice, `s ? t : e`, which is three conjunctions, is one variable for the loop, and so is an exclusive or, `a ? !b : b`: the two conjunctions inside are determined by `s`, `t`, and `e`, and have a variable only if something else reads them. The circuit stays as it is | every conjunction is a variable of the loop, with three clauses |

The largest of them has no switch yet: an array is kept as the writes that made it, and a read at a known address finds its write without a gate. A read at an address that is not known is a choice over the whole array, which is what the baseline pays everywhere.

### Sum, on a formula: not looking at every world

`loop`: a question about a formula goes to the loop; without it, to the truth table over the inputs of the formula. The loop has switches of its own, rules of its bracket and of its estimate:

| Switch | Knob | Keeps | What it is |
| --- | --- | --- | --- |
| `propagate` | bracket | the count | a clause with one open literal and no true one makes a half empty |
| `pure` | bracket | whether | a literal whose negation occurs in no open clause; off when counting, and off unless asked for with `-O pure` |
| `learn` | bracket | the count | a clause from every region found empty, by resolution to the first unique implication point |
| `reduce` | bracket | the count | learned clauses of more than average glue are forgotten |
| `watch` | bracket | the count | a clause is looked at only when one of two literals it watches becomes false; without it every clause is looked at in every bracket |
| `branch` | estimate | the answer | split on the open variable that learned clauses name most, for the first 25,000 clauses that a question looks at per clause of its formula, and 10 million if it counts; a question that asks whether and is not answered by then begins again, in order and with nothing learned, and one that counts goes on in order. It wins by 800 and more where words are compared and loses by up to 33 on pigeons into holes, and this is the one way of having both that was measured to beat each alone (`bitr-notebook.md`) |
| `phase` | estimate | the answer | first the half with the value the variable had last |
| `restart` | estimate | whether | give up all goals and begin again with what was learned; off when counting |
| `jump` | estimate | whether | after an empty region, go back to the region in which the learned clause implies a literal, and bracket and split that region again; off when counting |
| `carry` | bracket | whether | the questions of a run share one formula, and a clause learned for one is kept for the next: it keeps the literals that are false only by its question, so it follows from the definitions of gates, and the loop decides on all of the formula, not only on the question's cone; on by default only with `-no fork`, off when counting |

### Known techniques, by rule

What is known elsewhere, by the rule it is a use of: what it splits on or takes apart, what closes a goal for it, and what it keeps. The last column says whether bitr has it.

| Rule | Technique | How it uses the rule | In bitr |
| --- | --- | --- | --- |
| sum | truth table (babysat) | splits on the next bit; a goal is closed when nothing is open | `-no loop` |
| sum | DPLL | splits on a bit; unit propagation closes goals | `propagate` |
| sum | CDCL, for whether | splits on the most active bit; keeps a clause for every empty region, generalized by resolution; looks at regions again when it jumps back or restarts | `learn`, `reduce`, `watch`, `branch`, `phase`, `restart`, `jump` |
| sum | concrete simulation, explicit-state model checking | splits on every bit before the first step; running a world closes it | the reference |
| sum | symbolic execution | splits on the conditions the program counter depends on, in the order of time | `fork` |
| sum | bounded model checking by unrolling | never splits outside; all of it is one formula for the loop | `-no fork` |
| sum | incremental bounded model checking | what was learned about the frames two bounds share is not learned again | `carry` |
| sum | cube and conquer | a split that is handed in | by hand, as clauses |
| sum | invariants, lemmas | a part that is claimed to be empty | `constraint`, with `-lemmas` or `-ledger`, to a bound |
| sum, from the parts to the whole | state merging, visited states, decision diagrams, dynamic programming | two regions with the same future are one | `join`, `wait` |
| product | cone of influence | the states that no bad state depends on, and the bits a question does not reach | `cone`, and always |
| product | decisions within a domain, in IC3 | the gates of the formula that a question of `frames` does not reach | `reach` |
| product | word-level IC3, predicate abstraction | a lemma excludes states by conditions on words, not only by bits; a set of states gets the conditions that are true in all of it, and stays what it is | `conditions` |
| product | components in model counting, independent branches | parts that share no bit are counted apart | no; unit propagation does it for parts of one bit |
| bijection, by the identity | constant folding, structural hashing, rewriting, partial evaluation | a circuit that is equal on the region | `fold`, `hash`, `cancel`, `ask` |
| bijection, by the identity | gates of more than one kind in the formula, exclusive ors and multiplexers | the same worlds with fewer bits that are determined by others | `choice` |
| bijection | symmetry breaking, caching of components | a region that corresponds to one that is decided | no |
| bijection | reversible computing | the step, forward and backward | proven for RISC-R (`make identity`), not used to count |
| bijection, as a bound | induction over a loop, with an invariant | the states that a lemma allows at the head of the loop, which are more than a run reaches | `-cut`, for loops that write the same words in every pass |
| bijection, as a bound | k-induction | the states after k good steps from any state, which are more than a run reaches | `prove` |
| bijection, as a bound | IC3, property-directed reachability | the states that the lemmas of a number of steps allow, which are more than a run reaches; the lemmas are found | `frames`, `again` |
| bijection, as a bound | abstract interpretation | a map that is not one to one gives hi and not lo | no |

## The measure

Every run of bitr ends in three numbers, and every switch is a trade between them. They are about a run and not about the proof it finds, which is the same whatever it took.

- **Regions:** the sets of worlds that were looked at as one: a path taking a step, a region of the loop being bracketed, a row of a truth table. This is how much was searched.
- **Work:** what looking at them took: characters read, bits of the lines of a model evaluated, gates built, clauses written, clauses looked at, steps in the heap of variables to split on, and gates computed for a row, each counted as one. Work over regions is what a region costs, which is the price of not splitting it.
- **Kept:** what was there to be looked up at the most, in words: the gates and the bit vectors of the model, the largest formula with what was learned and not forgotten, and the states of the paths alive.

On the running example they are in the table above. Forking makes more regions of less work each, and the loop makes few regions and keeps a formula for it. Work is time without a clock: on mipster, which counts every instruction that bitr executes, a unit of work is 800 instructions, more or less by a factor of three, whatever the switches (`make measure`). `make map` writes the three numbers for every switch turned around, on the example, on formulas, and on models of binaries; what it shows so far, and what the three numbers do not show, is in `bitr-notebook.md`.

## What steers it

Each of the three things a technique may avoid is a decision, taken again and again: go on unrolling here or split, make bits of this word or keep it, ask now or go on. What these decisions should be steered by is the open question of this work, and the fewest numbers that do it would be its result. Measured so far (`bitr-notebook.md`): neither the open bits of a region nor its entropy say what it costs. What did, wherever bitr did not come back, is how many values a word that decides the shape of the circuit, a program counter or an address, can have in a region as far as the checker knows: one, and it is evaluated; a few, and the region is split; many, and it is blasted and left to the loop. That is a count again, of a word in a region; `fold`, `fork`, and `ask` are rules about it. Measured once: no gate is built as long as every such word has one known value, and after that about 195 and-gates per cell that an access to memory may mean. It is a hypothesis with one measurement.

## What bitr is

What of the architecture is built: bitr begins with the trivial claim about a model or a formula, and returns a proof, or at a bound an interval. It uses the sum rule everywhere, the product for the bits a question does not reach, and the bijection as equality on a region and, with a cut, as a bound. A lemma is taken as a `constraint` and checked to the bound, by the ledger of paths, which says how many worlds it takes out, or with `-lemmas`, which says whether it takes out any and prints one. A region is given with `-fix` and `-over`, and a witness with `-i`. A run on a formula writes its proof as a trace, which a checker that trusts only the formula replays. A run that stops at a bound says what its goals are (`-goals`): for each path at the bound how many worlds it has, where it is, and one of its worlds, which can be run. A lemma is proven for all bounds by a cut at the head of a loop that writes the same words in every pass (`-cut`), and with `frames` lemmas about bits and conditions on words are found and proven for all bounds. What is not there: a status of claims, a budget other than the bound, reading claims and witnesses, a cut for a loop that writes through an index it changes or for a recursion, counting with a cut, the product of independent parts, and a bijection that is one to one other than the identity.

**What handing a partial proof on saves,** measured on what is there (`bitr-notebook.md`). A region that is decided comes back as a clause of a formula or a constraint of a model, and its work is not done again. The way to a goal is: a partial proof has guards and no states. And one decided region among many goals saves nothing on a formula, since the loop does not split where the proof did. Checking is cheap where a claim names what it follows from: a learned clause in a trace names the clauses it was resolved from, and replaying a run takes less than the run.

None of this is new. The three rules are the first page of combinatorics. The loop and its cost are the self-reducibility of satisfiability and counting as search (Davis, Logemann, Loveland; Bacchus, Dalmao, Pitassi 2003; Jerrum, Valiant, Vazirani 1986), the trace of a search with sums and products is a proof and a circuit (Huang, Darwiche 2005; Sang, Bacchus, Beame, Kautz, Pitassi 2004), and cubes are a sum handed in. Equality on a region is partial evaluation, with the path conditions of symbolic execution as the regions (King 1976) and merged states (Kuznetsov, Kinder, Bucur, Candea 2012). A proof with goals is how an interactive prover works. What bitr adds is that the statements are executable and are about one object: one loop, the known solvers as settings of it, a ledger and a checker of traces that hold every run on a formula to the sum rule, and a ledger of paths that holds a counting run on a model to it where it is asked for.

## Using bitr

The commands of bitr, what `join`, `wait`, counting by the model checker, and the trace do in detail, and the make targets that check all of it are in `bitr-manual.md`. Every statement of this document that can be checked by a machine is checked by one of them; `make example` runs the running example in every way described here.

## Next

How the work goes on is in `CLAUDE.md`, under Process: a yardstick before the next optimization, a prediction and the cheapest experiment before a mechanism, and a switch stays only if it wins on the yardstick or makes a row of the table of known techniques real. What was measured, what was tried and taken out again, and what is open are in `bitr-notebook.md`.

`make yardstick` and `make map` say what a switch costs and gains, and `make others` puts bitr next to solvers and formulas that were not written for it. What is missing is models that were not written for bitr, which it cannot read yet, and a model checker to compare with.

Deliberately not there: a partial proof that says which switches to use on a region, backward checking, and cellfie. Bitr checked backward from a bad state with the inverse model, and lost to forward checking by orders of magnitude; that code, cellfie (a reversible cellular machine that runs RISC-R, with its layout compiler), bitr's product of two models, and the plans and measurements of both are in this repository at commit `62593875eecf` of the branch `RISC-R`.

## References

- Davis, Logemann, Loveland: A machine program for theorem-proving, 1962.
- Bacchus, Dalmao, Pitassi: Algorithms and complexity results for #SAT and Bayesian inference, FOCS 2003.
- Sang, Bacchus, Beame, Kautz, Pitassi: Combining component caching and clause learning for effective model counting, SAT 2004.
- Jerrum, Valiant, Vazirani: Random generation of combinatorial structures from a uniform distribution, 1986.
- Huang, Darwiche: DPLL with a trace, from SAT to knowledge compilation, IJCAI 2005.
- Bennett: Logical reversibility of computation, 1973.
- King: Symbolic execution and program testing, 1976.
- Kuznetsov, Kinder, Bucur, Candea: Efficient state merging in symbolic execution, PLDI 2012.

The references are from memory and are to be checked before they are cited elsewhere.
