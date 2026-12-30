# bitr: daily report

One section per day: what was done, each step as prediction against outcome, and what is next. The measurements themselves are in `bitr-notebook.md`; the benchmarks, the other checkers, and the scripts that run them are outside the repository, in `/root/bench` and `/root/others` on the machine of the session.

## 2026-12-11

**Set up.** Bitwuzla, Boolector's `btormc`, Pono, rIC3, and AVR built from GitHub. The models of HWMCC'24 (640, both word-level tracks) and the formulas of the main track of the SAT competition of 2024 with fewer than 50,000 clauses (188) downloaded. A runner that gives each checker a bound and a time and reads its answer and the depth of its witness.

**Bitr reads the BTOR2 of others.** It read rotor's BTOR2 only: 69 of 640 models parsed. Now 264 do: the parser makes `ones`, `redor`, `redand`, `redxor`, `xnor`, negated operands, and symbols after operands from the operators that rotor writes. The other 376 have words of more than 64 bits, which bitr does not hold, and says so where such a word is evaluated. Two bugs on the way, each found by a check: lines without a nid shared one value (found on the first model, bad after 1 step instead of 15), and refusing a sort of 128 bits refused rotor's own models (`make sim`). Checked by `make words` on a model with each operator, and by `make reversible`.

| step | predicted | outcome |
| --- | --- | --- |
| baseline on HWMCC'24, bound 50, 60 s | `btormc` answers ≥ 60% of 264; bitr `-no fork` about half of that; bitr with `fork` < 10%; equal depths | `btormc` 60%, holds; `-no fork` 22%, refuted; `fork` 12%, refuted narrowly; no depth disagrees, holds. Of 264: `btormc` 60%, AVR 55%, Pono 53%, rIC3 bit-level 50%, rIC3 word-level 44%; rIC3 too fails on the 32-bit arrays. Bitr takes 3 times `btormc`'s time where both answer |
| baseline on the SAT formulas, 60 s | kissat answers ≥ 3 times what the loop answers | refuted: 32 against 19 of 188, 1.7 times; the loop proves 4 small formulas that kissat does not answer in 60 s, one not in 110 s |
| the earlier frames told to later questions | conflicts halve on `anderson.3` | refuted: a third fewer there, none fewer on five other models; dropped |
| `block`, a blocking literal per watch | ≥ 25% less time on `anderson.3` and its hardest formula | refuted: 11% and 20% less time, work 2.4 times less; taken out (`2238001`, reverted) |

**What the first model says.** On `anderson.3` all checkers find the bad state at depth 14: rIC3 in 1.3 s, AVR in 1.2 to 2.4, `btormc` in 3.2, Pono in 3.9, bitr `-no fork` in 11. With `fork` bitr has no answer at bound 4: in a circuit every state of one bit is a choice between two constants, and paths go from 6 to 111 to 6,292 in three steps. Bitr's time is the loop, 72% in `propagate`; each question starts from an empty formula, and the questions of consecutive frames share all but one frame.

**Next.** Two candidates, each a quarter of the models:

1. *Arrays with an index of 32 bits* (75 models that bitr cannot start): an array that nothing was written to is kept as its reads, one value each, equal where their indices are, instead of all its elements. That changes how the bit blaster keeps arrays, the core, and is for ck to say go to; until then it is not started.
2. *Time* (130 models out of time, 3 times `btormc` where both answer): the loop's time on these models is in questions that share all but one frame of the unrolling and are each asked from an empty formula. The cheapest experiment first: how many of the clauses learned for one frame are about gates that the next frame's formula has as well, and would be true there.

**Evening: what one frame learns, kept for the next.** Measured outside bitr first: CaDiCaL 1.7.3 on bitr's own questions, written with the variables numbered by the gates of the graph, once frame by frame and once in a row with the bad state of each frame an assumption.

| step | predicted | outcome |
| --- | --- | --- |
| in a row on `anderson.3` | at most half the conflicts and half the time | refuted: two thirds of the conflicts, half the time; on a model of 48 frames a 17th of the time |
| in a row on the 24 models bitr `-no fork` answers in more than 10 s | at most a third of the time in total | holds: 229 s against 863 s, 27%; 9% in the median; 22 of the 24 ask the loop at all |

Part of the gain is what was learned, part is that the formula is read once and not once a frame; bitr does both a frame. So the next switch is incremental questions in the loop: clauses of gates added as the cone grows, the bad state of a frame an assumption, learned clauses kept. Margin, stated before it is built: half of bitr's time with `-no fork` on these 22 models, and no instance of the yardstick slower by more than a tenth.

The switch is drafted in `bitr-notebook.md` as `carry`. One decision is for ck before code: one formula for the whole run, shared by every question including those of `fork`, or one for the frames of `-no fork` only, where it was measured. Meanwhile: the four models that bitr refuses with "init array sort mismatch".

**Night: a profile of the slow models, and a repair.** On three of them the loop's search is 3% to 11% of the time; the rest is the table of bit vectors and `estimate`. The table compared every vector with 39,000 others on `a16-p074`, because `bv_hash` left the last literal of a vector out of the bits the table uses. Predicted at least 30% less time on the 24 models, measured 38% (705 s to 438 s), with regions, work, and kept unchanged everywhere: a repair, not a switch. Arrays of arrays (four models) are now refused as such. Next: `estimate`, which looks at every variable at every split, 15% to 71% of the time on those three models.

`estimate` now takes its variable from a heap by activity, the same variable the scan of all variables took: predicted 330 s or less on the 24 models, measured 175 s (from 461 s), with regions, work, and kept unchanged. With the hash, a quarter of this morning's time on these models. Both are repairs, not switches; for ck to overrule.

**Late: the table again, and memory.** With the hash and the heap `-no fork` answers 68 of 264 (from 59), where at least 85 was predicted: refuted. Fourteen models that ran out of time now run out of memory. A repair: the memory of the loop is now made for twice as many variables each time, not for exactly as many, since what was made before is not given back; `minepump_spec3_product45` from 7.4 GB to 1.4 and from 32 s to 7.7, regions, work, and kept unchanged. The `pals_lcr` and `eca` models keep 11 GB for another reason, the gates of hundreds of 32-bit divisions and multiplications a step; that is the next open question, and with it `carry`, which waits for ck.

**End of day.** With the four repairs (hash, heap, first open variable, memory of the loop) bitr answers 68 (`-no fork`) and 35 (`fork`) of 264, from 59 and 31, all at the depths of the other checkers. Of the 88 that `btormc` answers and bitr does not, 42 are arrays of 32-bit index and 43 are the loop's own search. Both next steps wait for ck: the arrays are a change to the core, and `carry` has one open choice of shape (one formula for the run, or for the frames of `-no fork`).

## 2026-12-12

ck says go on two things: arrays of 32-bit index (a change to the core, with its statement in `bitr.md`) and `carry` with one formula for the whole run. Arrays first, since they are 42 of the 88 models that `btormc` answers and bitr does not; all 42 stop where `btor2.h` makes an array of 2^32 elements.

Arrays: refuted before measured. Kept as what was written and as their reads (lab branch `arrays-lab`), all 42 models get past `btor2.h` and then need equality of whole arrays, which every one of them uses for the program's memory. That is a question of shape for ck, in the notebook.

`carry`: built in a copy, then as a switch, and taken out. The formula of the loop was one for the run, and what the loop learned for one question was kept for the next. On 24 models it took 55% of the time, where at most half was predicted; `qspiflash`, `a16`, `jm2006`, and `minepump` became 4 to 20 times faster, `anderson.3` 16% slower, and the yardstick 4% slower in all. On the way it showed three things the code did not say: without `watch` the clauses kept are never looked at; the order of decisions decides whether a question is 99 or 100,000 decisions deep, and the loop's recursion has a stack for no more than about 100,000; and a variable outside the question's cone need never be implied. The commit is on the local branch `carry-lab`, the paragraph in the notebook. What is left of the gap is `propagate` over watch lists that belong to the whole run.

The yardstick's largest row, `loop-64` with RISC-R, asked for two repairs of work that the measure did not count. A read at a constant index went back over every write at another constant index, 2 billion of them in a run; with the place a read arrives at remembered, and the first array below a write known, it is 1.8 million, first predicted at a factor of 100 and refuted at 10, then held with the second mechanism. Every step looked at all 3,153 lines of the model for the 48 it needs; now they are listed once. The row from 10.9 to 1.45 seconds, the yardstick where all answer from 28.6 to 15.6, the measures the same.

The HWMCC table with both repairs: `-no fork` answers 72 of 264 (from 68), `fork` 37 (from 35), nothing lost, the new bad state at the depth that AVR, Pono, and rIC3 find. The next row of the yardstick, `nested-recursion` with RISC-R, has two more things outside the measure. One, the pops of the heap before the first conflict, was refuted by a count before it was built; the other, the index of a write tested again at every read, was repaired, for 4.5% of the row's instructions and no time that shows. What is left there is the formula of every question propagated from level 0.

The heap of the loop is now made at the first split, of the variables open then, instead of all variables of the question, most of which are assigned before the first split: predicted at 6% on two rows, 8.6% and 4.4% measured, the yardstick by default from 15.64 to 15.21 seconds, the measures the same.

`carry`, measured again on today's code: 62% of the time on the 24 models, where 50% is the margin, and the yardstick 9% slower. It stays in the lab. A question's cone is encoded, watched, and examined again for every question, and that is now the largest part of what is left on the yardstick; what would take it out without the watch lists of the whole run is a formula that keeps per question only the clauses of the question, which is a question of shape for ck.

`block`, a blocking literal in the watch lists: built and taken out. It halved the clauses `propagate` looks at on `anderson.3` and saved nothing, since the search grew by 5% and the larger entries cost 4% to 6%. Where `propagate`'s 60 instructions a step go is not known yet.

The profile of `anderson.3` by line: the loop is not slow per conflict, 0.31 milliseconds against CaDiCaL's 0.22, it needs 2.4 times as many conflicts. `minimize`, the learned clause made smaller as every CDCL solver since MiniSat does, left out 44.5% of the literals learned, took 10% off `anderson.3`, and made the 24 models 2.25 times slower: built and taken out, and why it slows `dblclockfft` and `a16` by up to 30 times in regions is open.

Restarts: the loop began again after 32 empty regions and at every question from 32 again; on the 24 models that cost a third of the time. With the first restart after 512 the 24 models take 68% of the time, the yardstick what it took. Found because `minimize` made the search 30 times longer only with restarts on.

ck said go on a formula kept from question to question that watches only the question's clauses. A count before code refutes it: on the 24 models fewer than 1% of the clauses `carry` looks at are outside the question's cone, and on the yardstick rows where `carry` loses 29%, worth about 8% of their time where `carry` is 40% behind. What a question costs there is its cone propagated from level 0, and consecutive questions do not share guards. Not built; the next direction is for ck.

The HWMCC table again, with the heap made at the first split and restarts after 512: `-no fork` answers 75 of 264 (72 before), `fork` 40 (37), every bad state at the depth of before. Four sosylab models are new, each a bad state at depth 6; one is lost, `circular_pointer_top_w64_d8_e0`, which took 56 seconds and now takes 79, by the restarts after 512. Predicted were 76 and 38 with nothing lost, so the prediction missed by one model each way.

The heap is 27% of the time on `a16-p074`: 38 variables leave its top for every split. Keeping each variable's activity next to it in the heap changed no measure and took 4% off that model and 1% off the 24, where 5% was the condition. Not kept; what would help is fewer pops, not cheaper ones.

The 2.4 times more conflicts than CaDiCaL on `anderson.3`, probed on its 14 questions as DIMACS files: CaDiCaL with its search taken down to bitr's rules still needs 2.7 times fewer, and no rule turned off on either side, nor three ways of keeping activities tried in copies of bitr, closes the gap. What is left is how literals are propagated and which conflict is found first; that is the next count.

`queue`, CaDiCaL's way of choosing the variable bumped last, which halves CaDiCaL's conflicts on `anderson.3`: predicted to halve bitr's too, and refuted by a copy before it was built. Done as CaDiCaL does it, it takes 92% of bitr's conflicts on `anderson.3` and runs out of time on `a16-p074`. What makes bitr need 2.4 times CaDiCaL's conflicts is not how it chooses a variable.

The factor of 2.4 to CaDiCaL on `anderson.3` was not a rule of the search but a budget: a question that has looked at 10 million clauses forgets what it learned and goes on in order, chosen on small formulas before watched literals, and a question of model checking reaches it in less than a second. Without it bitr needs about as many conflicts as MiniSat with the same rules. On the HWMCC table it answers 107 of 264 models with `-no fork` instead of 75 and 49 with `fork` instead of 40, nothing lost, every bad state at the depth of before. Pigeons and the counting rows of the yardstick still need the budget, so it is now 25,000 clauses per clause of the formula for a question that asks whether and 10 million for one that counts: the yardstick as it was, the 24 models 91% of the time.

The budget per clause is in: a question that asks whether gets 25,000 clauses looked at per clause of its formula before it begins again in order, and one that counts keeps 10 million. `-no fork` answers 107 of the 264 HWMCC models (75 before), `fork` 49 (40), none lost; the yardstick 14.18 seconds against 14.23.

Where `-no fork` is still behind rIC3's bounded model checker on models of a few thousand variables, it is two things: on some, the formula kept from frame to frame, which is `carry`; on `cal41`, the cost of a conflict, which is twice MiniSat's with the same rules and as many conflicts, most of it memory. `minimize` again, on the questions of `cal41` and `kalman`: 93% of the time, where at most 80% was predicted; not built.

## 2026-12-13

The HWMCC table with the committed build: `-no fork` 107 of 264, `fork` 49, the same as without a budget, after one row that a neighbouring run's memory had stalled was run again alone.

Two repairs of the loop's cost per conflict, each a copy measured on the 26 questions of `cal41` and `kalman_bit_width_small` before it was built, where bitr takes twice MiniSat's time with as many conflicts: `minimize` again, 93% of the time where at most 80% was predicted, and a clause in one place in memory, 92.8% where at most 88% was predicted and 92% was the stop. Neither is built. What MiniSat does faster there is memory: the value of a variable, and literals of 64 bits where MiniSat's are 32.

ck says `carry` again. Put on today's code it met the budget per clause wrongly: the formula of the run counted only the clauses of its first question, so a question went on in order after a few million clauses looked at; the first table, stopped after 204 rows, had lost 6 bad states. With the budget per clause of the formula of the run: `-no fork` answers 118 of the 264 HWMCC models (107), `fork` 55 (49), one lost in both modes at the limit of time. The yardstick by default is 27% slower with it, from the rows of many questions with `fork`, so `carry` is on by default only without `fork`.

In the evening, why a question within a run of `carry` costs more than the same question afresh. On `counter_bit_width_large` the formula of the run, written out as a question begins and solved afresh, takes bitr 354 to 625 conflicts where the run spends 1,193 to 2,963; restoring activities, phases, ties, watches, or the literals of learned clauses one at a time does not close it. It is left open. On the slowest row of the yardstick, a forked path, the satisfiable questions share 99.3% of their cones with the questions before, and still `carry` makes them slower: 8% more instructions, 41% more cycles, a third more cache misses in `propagate`, and a heap made from the whole cone each time. So `carry` stays off with `fork`. Four predictions today, all refuted or left open, all in the notebook; nothing built.

## 2026-12-14

Past midnight, two counts on the slowest row of the yardstick, `nested-recursion-fail-1-35` RISC-R. Making words again for every frame looked like 93% of the gates asked for, but a gate asked for again is found by the hash at little cost: a table of words made the row 3% faster, not the 15% predicted, and is not built. The gates of the row are 99% products of words, and 56% of them reach a question. Then the HWMCC tables read again, models without arrays: against Pono bitr `-no fork` misses one model, and on the 82 both answer it takes 222 s against 986 s. (Corrected on 2026-12-16: this said Pono and rIC3, but rIC3's results were not in it; see there.)

Then `circular_pointer_top_w64_d8_e0`, 11.8 s against Pono's 2.3 s: the same number of conflicts as MiniSat at bitr's rules, twice its cost per conflict, and three times more that MiniSat gains by eliminating variables, which it does not gain on five other slow models. Writing its questions out for MiniSat showed that `bitr -sat` took minutes on formulas of 100,000 variables and more, all in `count_add`, which halved a mantissa long after it was zero. Repaired: the same output, 137 s to 1.2 s on one of them, the model checker unchanged; `make reversible` passes.

The SAT competition slice run again with the repair: 20 of 188 answered, one more than before, kissat 32. The time `count_add` took was on formulas the loop does not answer within the minute anyway.

`pals_lcr` 6.1, 38 s: its questions one at a time take bitr many more conflicts than MiniSat, but with the variables renamed at random bitr takes fewer, and both swing by a factor of ten and more. Comparisons of the search are made over renamings from now on. bitr's own order is worse than a random one by 1.53 on 11 questions, by two questions of one model; nothing to build.

## 2026-12-16

A correction. The comparison of 2026-12-14 left rIC3 out by mistake, a table with its results on arrays only. With it, 161 models without arrays, bound 50, 60 s: rIC3's `bmc` answers 111, bitr `-no fork` 99, and on the 98 both answer rIC3 takes 188 s and bitr 390 s. bitr is ahead of Pono (83 answers) and AVR (98) in time, and behind rIC3, by 13 models it does not answer, four of them for memory, and by a factor of two in time. The notebook has the table and the models.

Then where rIC3's lead comes from. Not from making models smaller first: without its simplifications it is still far ahead on nine of ten models. Its solver, CaDiCaL, taken down to bitr's rules on bitr's questions, gains most from one pair of rules, the variables of the last conflicts first and restarts when learned clauses get worse; either alone gives nothing steady. Built in a copy, `recent` cuts the conflicts of `cal41` to 18% and of `kalman_bit_width_small` to 41%, but over five models it takes as long as before, and on 52 models at bound 50 it takes 94% of the time, answers none of the nine that only rIC3 answers, and loses one. Both predictions on time are refuted, and it is not built.

Then the nine models themselves. bitr's questions on them are solved 3 to 16 times faster by CaDiCaL, so the formula is not the reason, and the rule that does worst in bitr is what it forgets: without forgetting, all of seven models take fewer conflicts and less time. Two gentler rules save a third of the conflicts and a quarter of the time at small bounds, over three orders of the variables. At bound 50 they miss the margin: 95% of the time on 43 models where at most 85% was predicted, none lost, and none of the nine answered. Not built either.

Then memory, which is what four models that rIC3 answers were missing. Most of what bitr held there was not the model: tables that grow leave their old copies behind, since C\* has no `free`, and 13 of 44 words for a gate and a variable were read by no one. Now a table is made once as large as it will be at the bound, estimated from what the last step added. Two versions were refuted first, one by a model it lost and one by the memory of another. The third holds: the same search to the count on all models, 42% of the memory and 92% of the time on the 99 models that bitr answered, and three more answered, 102 of 161 now, with rIC3 at 111. `make reversible` passes.

## 2026-12-17

The memory repair is in, with `make reversible` passing on Linux. It did not pass on macOS and Windows on GitHub, and has not since 2026-11-29, commit `cb30a864`, which the reports until today did not say. Reproduced here with clang and with gcc on a stack of 2 MB: not bitr but the checker of its traces crashed in `make solver`, since it called itself for every implied literal, 153,526 in one trace. It is a loop now, agrees with the one before on 60 traces and on 180 damaged ones, and needs less than 256 KB of stack for that trace. `make reversible` passes with gcc, with clang, and with clang on 2 MB. Whether that was all that failed there, the runs on GitHub will say. They say: Windows passes, for the first time since November 29, and macOS is open, since GitHub had no machine for it.

A new switch, `choice`, on by default: a choice, `s ? t : e`, and an exclusive or are one variable of the loop and not three. It came out of the question why `elevator_spec1_product19` ends in no memory: most of its gates are comparisons, and over 110 models 47% of the gates, by the median, are only the inside of a choice. On the 102 models that bitr answered at bound 50, in a copy, every answer is the same, in 58% of the time and 76% of the memory, and two more are answered, `counter_bit_width_large`, which only rIC3 had, and `cal182`: 104 of 161, rIC3 111. The switch itself was run on 36 of them, with the copy's time. The yardstick takes 92%; `factor-2` is a fifth slower, which the prediction had excluded, and 20 other factorings take 0.70 of the time, so that row is taken for one search and the switch is kept. `elevator_spec1_product19` still ends in no memory: the limit up to which tables are made for the bound at once counts gates, and what is kept are variables now. So the limit is now in words, estimated from gates, variables, clauses, and literals, within 12% of what the large runs take: `elevator_spec1_product19` is answered, with 4.1 GB, and all 161 models run with the final build give 105, none lost. At bound 100 it is the same 22 of 47.

On GitHub Linux and Windows pass with `choice`; macOS was not run, since there was no machine for it, twice; with the limit in words it was, and failed, for a second reason: `make ledger` makes a wrong trace with an address of `sed` that only GNU's has, since December 1, commit `a12d93e5`. Reproduced with `sed --posix`, and the trace is made by `awk` now. It failed once more, and earlier than that, in `make bmc`: a witness is the byte 255, the program prints it, and the `sed` of macOS refuses bytes that are no UTF-8, so the exit code was empty. Reproduced with tools that refuse them as well, with which `make reversible` passes now; what a program prints is read with `LC_ALL=C`. With that, commit `468a3b01`, Linux, Windows, and macOS pass, all three for the first time since November 29.

A literal has its value in a table of its own now, where it was the value of its variable and then its sign, two branches: the same search, with the same measure, in 86.5% of the time on eight models, 92% predicted. At bound 50 it is the same 105 of 161.

## 2026-12-18

Why bitr needs so many conflicts on the eight models that only rIC3 answers. Not its formula and not its search: asked the same questions, one at a time, bitr is as good as CaDiCaL with bitr's rules, and both grow sixfold a frame on `a16-p128`. Asked one after the other, CaDiCaL stays flat, from what the questions before learned, and bitr did not, since with `carry` the loop decided only on the variables of the question's cone. A clause learned before has literals outside the cone, which were never decided, so it never implied anything. Four other guesses were refuted on the way, each in the notebook: the activities, the clauses forgotten, the bad state as a unit, the restarts.

The repair: with `carry` the loop decides on every variable of the formula of the run. `a16-p128` to bound 9 in 1.8 s instead of 17. All 161 models at bound 50, 60 s: 107 answered, 105 before, new `diffeq` and `gcd`, none lost, every answer the same, 0.83 of the time on the 105. rIC3 answers 111. It is a repair of `carry` and not a switch, as ck decided, and `make reversible` passes.

What is left: six models that only rIC3 answers. On `93.c` bitr needs 50,000 to 100,000 conflicts a question at bound 39 to 41, CaDiCaL 15,000 to 35,000, and no single rule of CaDiCaL explains it. On `mod3` the conflicts are not the trouble but their cost: on one of its questions bitr executes 18.2 billion instructions, MiniSat 3.77 billion, at about the same instructions per cycle, and 62% of bitr's time is in `propagate`. Its learned clauses have 134 literals, MiniSat's 80 without minimizing; an earlier factor of five against CaDiCaL was its minimizing, as MiniSat showed. Two savings in `propagate` were refuted: examining a clause once (11 times fewer literals examined, no time gained) and blocking literals in the watches (a conflict 0.73 of the time on one formula, but on the 161 0.977 of the time, against 0.9 stated before; 108 answered). Skipping clauses changes which clause implies a literal, and with it the search, so a saving there is measured over many searches, not on one formula. The cleanup of the repair keeps every measure; GitHub runs it green on Linux and Windows.

## 2026-12-19

The factor of four a conflict against MiniSat was against a MiniSat that eliminates variables before it searches. Without that it is 2.3: bitr goes back 5 levels a conflict where MiniSat goes back 2, which costs 1.3 times the literals implied, and looks at 5.3 clauses a literal implied where MiniSat looks at 1.9. On `mod3` the gap is then 1.6 times the conflicts, 1.3 the literals implied a conflict, 1.75 the cost of one, and 1.4 the elimination of variables. That elimination helps MiniSat on questions of `mod3` and `93.c` and hurts on `a16-p128`, one search each. What is next changes the shape of bitr, a rule that makes each question smaller, the rules of the search together, or the cost of a conflict over many searches, and is ck's to decide.

## 2026-12-20

`recent` again, as ck chose: split on the variables of the last conflicts and restart by the levels of the clauses learned, now that `carry` keeps what it learned useful. Refuted on the 161 at bound 50: 104 answered against 107, three lost, 1.39 times the time, though it halves the conflicts on `mod3` at bound 9. Taken out again, with the numbers in the notebook.

How much one search says: the build of the repo in three orders of its ties answers 104 to 107 of the 161 and varies by 12% in time, and four models are answered in some orders only. So one search tells a third apart and not a tenth. Blocking literals over three orders take 0.959 of the time, where 0.9 was the mark, and stay out. Switches that change the search are measured over three orders from now on.

## 2026-12-21

A new way to measure, as ck asked: who answers what, by kind of benchmark, against what HWMCC says, and a ledger of the gap with a ceiling for each next step. On the 161 HWMCC models, hardware and software apart, bitr is about even with rIC3 and ahead of Pono and AVR; rIC3 answers 69 and 42, bitr 65 and 41. On rotor's models of selfie's 18 examples bitr finds all 18 bad states in under a second each, btormc 6, AVR 3, rIC3 and Pono none: they make bits of all of memory. That holds the second prediction, by far.

The ledger: of the 54 models bitr never answers at bound 50, 25 are safe and 17 unknown by HWMCC (the first prediction, at least half safe, refuted narrowly), 47 nobody here answers, and on 47 no tool even gets past bound 50 in 60 s. Seven only others answer. On six of them bitr runs out of memory before it is slow, 12 GB after 100 to 400 s, where rIC3 answers in 12 to 39 s; on `93.c` it is 11 times slower. No single factor flips more than 5 models, the third prediction, held at the mark. For HWMCC, where a safe model counts only with a proof, an engine that proves has a ceiling of 101 models, more than everything else together; that is a change of shape and ck's to decide.

## 2026-12-22

ck chose the order: memory first, then an engine that proves, then the cost of a conflict. What fills memory on the models where bitr ran out of it: the literals of learned clauses that were forgotten, 94% and 98% of all literals on `mod3` and `a16-p128`, since with `carry` the run has one formula and a forgotten clause kept its literals. The repair: a forgotten clause gives them back. No search changes, all 161 give the same answers and regions in 0.987 of the time, `make reversible` passes. No model of the six runs out of memory any more, and with 600 s `mod3`, `a16-p012`, and `a16-p018` are answered, slower than rIC3 by 12, 15, and 40 times. The memory still grows, slower: 4.7 GB on `mod3` in 474 s, where at most 1 GB was predicted. Next is the shape of an engine that proves, for ck to decide.

## 2026-12-23

What an engine that proves could gain, measured on the others before anything is built: of the 101 safe models rIC3's IC3 proves 71 in 60 s, k-induction, rIC3's or Pono's, 38. ck chose k-induction first. Without rIC3's simplifications, which bitr does not have, its k-induction proves 32, and 29 of these with at most three steps, `mod3` among them in 1.2 s, which bitr does not even answer to bound 50 in a minute. The statement for `bitr.md` and the prediction are with ck. On the way a repair of a count: `remembered_words` is carried from question to question with `carry`, and no longer goes below zero; the same regions and work on all 161 models.

**Afternoon: bitr proves.** ck said go to the statement and the prediction (`a577ab45`).

| step | predicted | outcome |
| --- | --- | --- |
| models rewritten to start in any state, today's bitr, k at most 3 | at least 24 of the 29 that rIC3 proves | holds: 28, at the same k; none of the 40 bad models proved |
| `prove`, induction over steps, off by default | at least 28 of the 101 safe models proved in 60 s, `mod3` among them; no bad model called safe; without it nothing changes | holds: 33 proved, 31 of them as BTOR2 means the model; `mod3` in 15.9 s; no bad one; the same answers and measures on the 107 answered without it |

**Found on the way.** bitr keeps the value of a state without `next`, which by BTOR2 is an input: 54 of the 161 models have such states, and on two of them the proof, and the bounded answer, depend on it. And the loop calls itself for every split: with `prove` 13 models overflow a stack of 8 MB, 11 of which bitr answers without it. With `prove` 93 of the 161 are answered, about 102 with a larger stack, and without it 107, so it stays off by default.

**Next.** For ck: whether a state without `next` becomes an input, and whether `count_region` becomes a loop. GitHub: Linux and Windows pass on `02f9f23a` and `30a4a49e`; the macOS jobs did not start, since no machine was free.

**Evening: a state without `next` is an input.** ck said go to both.

| step | predicted | outcome |
| --- | --- | --- |
| a state without `next` is open in every step, as BTOR2 has it | the same answers on the 161 but for two models, 105 answered, and 31 proved with `prove` | holds, exactly; the same measures on every model without such a state |

On a small model made for it, bitr as it was proved that no bad state is ever reached, and one is after two instructions; that model is in `make words` now.

| step | predicted | outcome |
| --- | --- | --- |
| `count_region` as a loop and not a recursion | the same traces, regions, work, and kept; at most 1.02 of the time; with `prove` no crash and at least 9 of the 13 answered | holds: the same, 0.990 of the time, no crash, 9 answered |

With `prove` bitr now answers 100 of the 161, 31 of them with a proof, and 105 without it.

**Late evening: a budget for `prove`.** ck said go. Counted on the 161 first: a share of the work of the bounded check gives nothing that a constant does not, so the questions from any state have 100 million units of work in all.

| step | predicted | outcome |
| --- | --- | --- |
| a budget of 100 million for the questions from any state | at least 105 of the 161 answered, at least 27 proved, the nine models lost to `prove` answered again; without `prove` nothing changes | 105 answered and 28 proved, instead of 100 and 31; seven of the nine answered again, two run out of 6 GB instead; nothing changes without it |

With `prove` bitr now answers as many models as without it, 28 of them with a proof, in 1.8 times the time.

**The memory of the two models.** Measured in a copy, nothing changed: while `prove` asks, a step adds the gates of both checks, so the tables of the run no longer fit when they are made for the bound at once, and double instead. A higher limit does not bring the two models back. GitHub: Linux and Windows pass on `6ee45eeb`; the macOS jobs got no machine.

**The cost of a conflict.** What ck chose as third, measured on 86 slow models over three orders: most of the time is propagation, and 89% of the clauses looked at, by the median, have 2 or 3 literals.

## 2026-12-24

**Short clauses in the watch lists: refuted, and not built.** Predicted, with ck's go: at most 0.8 of the time if clauses of 2 or 3 literals are kept in the watch lists themselves, and nothing is built if a copy needs more than 0.85 of the time per literal implied on 12 models in three orders. It needs 0.88. A look at a clause is cheaper, but a clause of 3 literals is then looked at for each of its three literals and not for two. The code of bitr is unchanged; the notebook has the numbers.

## 2026-12-26

**IC3, before it is built.** Without its simplifications and refinements rIC3's IC3 still proves 62 of the 101 safe models, most of them within a second; bitr's `prove` proves 28. The statement and the prediction, at least 45 proved by bitr alone, are in the notebook, with ck's go.

**`frames`: 54 of the 101 safe models proved.** First a copy, which proves all of the 15 models chosen for it, where 10 were asked for. Then the switch, off by default, with its statement in `bitr.md` and its check, `make frames`.

| predicted | held |
| --- | --- |
| at least 45 of the 101 safe models proved in 60 s | 54, 39 of them within a second; `prove` has 28, both together 55 |
| none of the 40 bad models proved | none |
| without the switch the same answers, regions, and work on all 161 | the same, in 1.015 of the time |
| another solver confirms the lemmas | btormc, for all 54 |

rIC3 proves 71, or 62 without its simplifications and refinements. The bad states that `frames` finds are found again by the bounded check, which showed a mistake in tables that were kept from one formula to the next, now repaired.

**Next,** for ck to decide: how the bounded check, `prove`, and `frames` share the time.

## 2026-12-27

**A budget for `frames`: held.** The bounded check, `prove`, and `frames` now share the time: `frames` goes first with 200 million units of work, about 9 s, then the bounded check with `prove` and its 100 million. Predicted from a replay of the runs that were there, with ck's go.

| predicted, on the 161 models at 60 s | held |
| --- | --- |
| at least 48 proved | 50, all safe; with `prove` alone it was 28 |
| at least 21 bad states found | 21; the bounded check alone finds 22 |
| at least 104 answered in all | 104; the bounded check alone answers 105, without a proof |
| no bad model proved, and nothing changes without the switches | none, and the same answers, regions, work, and kept |

It costs time: the 102 models answered either way take 670 s instead of 260. Both switches stay off by default.

**`reach`: a question of `frames` decides only what it reaches.** 87% of the time of `frames` was in questions answered yes, in which every variable of the formula was decided, though half of the models need at most half of them. By the corollary of the product the others need no decision.

| predicted | outcome |
| --- | --- |
| at most half the time for a question where at most 60% is reached | 0.42, held |
| at least 52 proved with both budgets, in the order bitr has | 47, refuted; it was 50 |
| at least 2 more proved over four orders, at the same work | 0.5 more, refuted; but in 0.7 of the time |
| at least 2 more proved over three new orders, at the same time | 3.7 more, 50.0 against 46.3, or 2.7 without a model that was close to the limit, held |

The first two criteria were bad ones: a different order of the variables alone moves the number of proofs by about three, and work does not count what a decision costs. The third was the last, and was written down before its runs. btormc confirms all 54 proofs found without a budget.

**From today** ck leaves the decisions to the notebook: a prediction before the code, as before, and no question for each step.

**The steps of the heap are work: missed by half a model, and kept.** A decision costs steps in the heap of the variables, which the measure of work did not count, so a budget in work was not one in time. Now they count, in every run.

| predicted, over three orders | outcome |
| --- | --- |
| at least 1.5 more proved, by the mean | 1.0 more, 49.3 against 48.3, missed |
| at least 21 bad states found and 104 answered | 21.3 and 104.3; before it was 21.7 and 104.7 |
| without the switches nothing changes, in at most 1.02 of the time | nothing, in 1.006 of the time |

The one more proof comes from the budget of `prove`, on the same model each time; the larger budget of `frames` proves nothing more, and another model no longer reaches its bound in 60 s. The criterion to go back, no more proved or fewer than 103 answered, was not reached, so it stays, for the measure and not for the gain. A smaller heap was tried in three copies and not built.

GitHub: Linux and Windows pass on `92c54ca9`; the macOS job got no machine.

**Next:** what makes a question of `frames` cheap, or another question, on the software models, where nearly everything is reached. More time alone does not help there.

## 2026-12-28

**`recall`, a world answers every question that it is a world of: refuted, and taken out.** Most of what `frames` does is to ask whether an element of a lemma can be left out, and most answers are yes, it cannot, with a world that shows it. Counted on 152 models, the worlds found before have the answer to more than half of these questions, worth 41% of the budget. So the last 256 worlds were kept and looked at first.

| predicted, over three orders | outcome |
| --- | --- |
| at least 2 more proved, by the mean | 1.0 more, 50.3 against 49.3 |
| at least 21 bad states found and 104 answered | 21.3 and 104.0, held |
| between 1 and 2 more, at most 0.8 of the time where both prove | 1.04 |

The worlds answer the cheap questions; those that are left cost more, since the loop had learned from the cheap ones. The code of bitr is unchanged; the notebook has the numbers and where the patch is.

**rIC3's refinements, one at a time,** prove at most two more of the 53 safe models that bitr does not prove, so they are not next.

**`rest`, a question is answered yes as soon as what the answer rests on is decided: refuted twice, and out.** 50 to 70% of the instructions of `frames` are the heap of the variables to split on, so a copy splits only where something that the answer rests on is open.

| predicted, over three orders | outcome |
| --- | --- |
| with the budgets, at least 3 more proved, by the mean | 0.3 more, 49.7 against 49.3 |
| `frames` alone without a budget, 60 s, 101 safe models, at least 3 more | 1.3 more, 56.0 against 54.7 |

It has twice the lemmas with the same budget, and takes 0.66 of the time where both prove. But 43 of the 101 safe models are proved in no run, with `rest` or without. The second test was a second try after a miss, stated as the last one beforehand. The code of bitr is unchanged.

**`usual`, of the elements of a cube the ones that lemmas had lately are kept: refuted by the cheap count, and out.** rIC3 has such an order and `frames` has not. On eight models in three orders it takes 0.83 of the questions by the median, where at most half was predicted and 0.7 was the stop. The order of the variables alone moves the same proof by up to 8 times. Several short attempts in place of a long one do not prove more either, counted on runs that were there. What is counted next: which engines of others prove the 43 safe models that `frames` never proves.

**`conditions`, an element of a cube is a bit of the state or a condition on the state: two misses, and the third version is in.** A lemma of `frames` excludes values of bits, and that k is i + j takes many of these. So a comparison of words, from the model or that two words are equal, may be an element as well. AVR proves 9 of the 43 in 60 s, and rIC3 13, or 15 with gates as elements.

| predicted | outcome |
| --- | --- |
| at least 4 of the 43 proved | 6, held |
| on the 101, three orders, at least 3 more by the mean than 54.7 | 2.3 more, 57.0, missed |
| none of the 40 bad models proved | none, held |

It gains models that take 60 s and more without it in less than 2 s, and loses `cal182`, which takes 0.1 s without it, since every cube got the values of all conditions and became smaller. In the second version a cube gets only the conditions that all its states have, and stays what it is. That proves 61.3 of the 101, and 1.3 fewer of 63 models of HWMCC 2020 not looked at before, where 1 more was asked for: a miss as well. The third version, stated as the last one, compares two words only if the model brings them together. It held on all it was asked for, and is in bitr, as the switch `conditions` of `frames`, on by default:

| `frames` alone, 60 s, mean of three orders | without | with | asked for |
| --- | --- | --- | --- |
| 101 safe models | 54.7 | 58.3 | 57.7 |
| 63 safe models of HWMCC 2020 | 35.3 | 35.0 | 34.8 |
| 187 models of the tests of AVR, new here | 126 | 129 | 127 |

btormc confirms all 195 proofs that bitr writes on 425 models, none of which is of a bad one. That two counters are always equal is 2 lemmas now, and 98 at 32 bits without.

With the budgets, on the 161, in three orders, it holds as well: 55.0 proved by the mean where it was 49.3 (at least 2 more were predicted), 21.0 bad states found (21.3 before, at least 21 predicted), 105.3 answered (104.3 before). One bad state is found in one order only now, since `frames` takes time that the bounded check needs there. A first count said 58.7 and was wrong, by the script that counted and not by bitr; the runs were made again.

**A bound of 1,000 in place of 50: refuted.** 0.3 more proved by the mean of three orders, where at least 2 were predicted. The runs stay at 50.

**`equal`, bits of the state that are equal in every state reached are one bit: refuted, and out.** Without its own version of this, rIC3 loses 4 of the 101 with k-induction, just the number asked for before a copy was made.

| predicted, on the 161, three orders | outcome |
| --- | --- |
| at least 3 more proved by the mean, 2 is the stop | 1.3 more, 56.3 against 55.0 |
| at least 21 bad states found | 20.7 |
| at least 105 answered | 98.7 |
| no bad model proved, and every proof of `frames` confirmed | held, all 55 |

It proves `fib_30` and `kalman_bit_width_small` in every order. Most of the answers lost are runs that end for want of memory, with the gates that the search left behind; repaired, it would prove 57.3 at best, which is still a miss, so there is no second version. The code of bitr is unchanged.

**`cone`, a state that no bad state and no constraint depends on is not stepped: in bitr, on by default.** On one family of models 55 of 4,300 states matter, and bitr stepped all of them. 57 of the 161 models have such states.

| predicted, on the 161, three orders | outcome |
| --- | --- |
| at most 0.6 of the time where both answer | 0.603, missed; measured once more side by side, which was to decide: 0.51 |
| at least 1 more proved by the mean than 55.0 | 54.7, missed |
| at least 21 bad states found, 105 answered | 20.7, missed by a run that took 58.5 of 60 s before, and 105.3 |
| no bad model proved | none |

It is less work and not a better proof. More memory helps neither: with 13 GB in place of 6, two of 22 models that ran out of it come to the bound, and nothing more is proved.

**`again`, at the bound of the bounded check `frames` goes on without a budget and without a bound: in bitr, off by default.** A budget is there so that the other question has its turn. When that is answered nothing waits any more.

| predicted | outcome |
| --- | --- |
| on the 161, three orders, at least 58.7 proved by the mean | 59.3, where it was 54.7 |
| no answer lost, no bad model proved | none |
| every proof of `frames` on the 101 confirmed by btormc | all 58 |
| at least 3 more of 63 models of HWMCC 2020 proved | none more, missed |

On HWMCC 2020 the bounded check does not come to its bound in 60 s on 41 of the 63, so `frames` has no second turn, although it proves 35 of them when it is alone and `frames` with its budget 19. How the two should take turns is what is counted next.

GitHub: Linux, Windows, macOS, and the autograder pass on `605db263`.

## 2026-12-29

**`again`, `frames` and the bounded check take turns, each with twice the work of the one before: held, and in bitr.** The numbers for the 161 were wrong here for some hours: the three orders were one order run three times, by a mistake of the script that makes them. They are run again, and the table has the real ones. Who is interrupted gives up the question at hand and asks it again in its next turn, `frames` with its lemmas and the bounded check with its paths. What a turn has to keep was measured first: with its lemmas and nothing else, `frames` proves the same 36 of 63 models as without interruptions, with 1.20 times the work.

| predicted | outcome |
| --- | --- |
| at least 26 of 63 models of HWMCC 2020 proved | 35, where it was 19 |
| on the 161, three orders, at least 59.3 proved by the mean | 60.0, where it was 59.3 |
| at least 20.7 bad states found | 21.0, as before |
| no bad model proved | none |
| every proof of `frames` on the 101 confirmed by btormc | all 58 |
| nothing changes without `again` | the same measures in all 95 runs compared |

One bad state is found in one order less, and one model is proved in two orders more. The new check is `make turns`. `make clean` does not remove its four files yet; git ignores them.

GitHub, on `df40ce37`: Linux, Windows, and the autograder pass; the job on macOS was cancelled before it began.

**A bad state that `frames` finds is a run, and is evaluated in place of being searched for again: missed on the 161, held on models not looked at, and in bitr.**

| predicted | outcome |
| --- | --- |
| on the 161, three orders, at least 22.7 bad states found by the mean | 21.7, where it was 21.0: missed |
| then, on 34 bad models of HWMCC 2020, at least 2 more by the mean, none lost | 8.7, where it was 5.0; none lost |
| none of the 63 safe ones found bad | none |

The 22.7 came from the wrong numbers above, and only two models of the 161 could tell; so the second test was stated before it was run, on models that were not used for this, as the last one. The four models that are new are bad by btormc, Pono, or rIC3 as well. A witness may now be longer than the shortest. bitr ends with an error if a run that `frames` found reaches no bad state.

GitHub, on `f94f273c`: Linux, Windows, the autograder, and macOS all pass.

**`known`, the bounded check does not ask what the lemmas of `frames` say already: missed, and taken out.**

| predicted, three orders | outcome |
| --- | --- |
| at least 31.4 bad states found on the 74 bad models, by the mean | 29.7, where it was 30.3: missed |
| on the 161 at least 59.3 proved | 60.0, as before |
| on the 63 of HWMCC 2020 at least 34 proved | 35, as before |
| no bad model proved, no bad state too early | none |

The models it was meant for ran out of memory one question later. Of the 161, 14 end this way, after 3 to 33 s of the 60, in every order.

**Where bad states are lost.** Of the 74 bad models 42 are found in no order; 24 of them are one family, the data integrity models of HWMCC 2019. On a small one btormc finds the bad state in 9 s, rIC3 in 2.4 s, and bitr's bounded check not in 100 s. It is not the formula: CaDiCaL answers bitr's own question for step 15 in 0.7 s and 23,575 conflicts, bitr in 15.6 s and 172,455.

**`minimize` and other restarts, for these models: stopped, not built.**

| predicted | outcome |
| --- | --- |
| at most 60,000 conflicts on step 15, stop above 100,000 | 69,154: missed |
| at least 3 of six models found in 60 s, stop below 2 | 1: stopped |

More time for `frames` on the 14 models that run out of memory was counted first and would answer none of them, so it is not built.

**Two ways to choose where to split, in turns: held on the questions, missed on the models, not built.** CaDiCaL takes turns between two ways to search and bitr has one of them; held to that one, CaDiCaL is as slow as bitr on the model above.

| predicted | outcome |
| --- | --- |
| at most 40,000 conflicts on step 15 | 32,793, where it is 172,455 |
| the bounded check alone finds at least 3 of five models | 3, where it is 0 |
| with `frames`, `prove`, `again`, three orders, at least 32.3 bad states found | 30.3, as before: missed |
| at least 59.3 of the 161 proved, and 34 of the 63 | 60.3 and 35 |

In the full run the bounded check has only a part of the 60 s, and the three models need more than that.

**What a question of `frames` costs.** rIC3's IC3 finds 16 of the 42 bad models that bitr never finds, and `frames` alone none of them in 60 s. It is no technique that bitr lacks: with its preprocessing and three others turned off rIC3 still finds 10 of 13. It is the cost of a question, 13 to 42 µs where `frames` takes 100 to 250. A question of `frames` has about one conflict, and bitr remembers 20,000 to 39,000 learned clauses for it.

**`frames` forgets the learned clauses that it did not use: missed, not built.** Alone, it asks 1.46 times the questions and finds 2 of those 13 models.

| predicted | outcome |
| --- | --- |
| with `frames`, `prove`, `again`, three orders, at least 31.3 bad states found | 29.3, where it is 30.3: missed |
| at least 59.7 of the 161 proved | 61.0, where it is 60.0 |
| at least 35 of 63 models of HWMCC 2020 proved | 24, where it is 35: missed |
| no answer contradicts what is known | none does |

The 11 proofs lost are all of one family, `cal`. Two of them looked at again need 1.5 and 4 times the time, and 2 and 4.4 times the conflicts: there the learned clauses that were forgotten were needed again. The 13 models that the rule was made for have short questions, and these do not.

**What a cheaper question of `frames` would be worth: 12 of 110 models at most.** `frames` alone, 300 s in place of 60, on the models that bitr answers in no order: 8 answered between 60 and 180 s, and 4 more until 300 s. At most 10 and 5 were predicted.

**A learned clause is remembered as long as it is worth it: stopped, not built.** A clause was forgotten when looking at it had taken as much work as learning it, a rule without a number to choose.

| predicted, `frames` alone, 60 s | outcome |
| --- | --- |
| at least 3 of 13 bad models found, stop below 2 | 0 and 1 in two copies: stopped |
| all 11 of `cal` proved, in at most 1.1 of the time | 11, in 1.08 and 1.03 |

It looks at up to 40% fewer clauses and asks only about 10% more questions: what an entry of a watch list takes is about a miss of the cache, whatever is counted.

**Words of more than 64 bits: held, and in bitr.** 158 of the 319 bit-vector models of HWMCC 2024 have words of more than 64 bits, and bitr refused them; the 161 models it is measured on are the others, so no measurement showed it. A wide word is now several words, a rule of the parser: the loop, the simulator, and the reference are as they were.

| predicted, on the 107 such models smaller than 10 MB, 60 s | by a script first | bitr |
| --- | --- | --- |
| at least 25 of 72 of HWMCC 2024 answered | 25 | 28 |
| at least 6 of 35 of HWMCC 2020 | 11 | 13 |
| no answer that contradicts the competition or btormc | none | none |

Nothing changes on 250 models without such words. Division of wide words, and arrays of them, are not supported. bitr also reads `nand` and `nor` now. **Next:** memory. Of the 44 of the 72 that are not answered 33 end because bitr asks for more than 6 GB, some after 3 s.

GitHub, on `76749c93`: Linux, Windows, macOS, and the autograder all pass.

**What memory is asked for in vain: mostly the measurement was wrong.** The limit of 6 GB was on the addresses that a program asks for, and bitr asks for tables as large as at the bound, which it may never touch. Of the 33 models that ended this way 7 are answered as they are if the limit is on the memory that is used, all `Ridecore` models, bad as the competition says. From now on it is.

| predicted | outcome |
| --- | --- |
| with that, outgrown tables given back, and fewer conditions in `frames`, at least 10 of the 33 answered, stop below 4 | 9: missed by one |
| fewer conditions in `frames` change nothing on at least 245 of 258 models | they change 48: refuted, not built |

**The new baseline.** With the limit on memory used and the models with wide words, three orders: 48, 48, and 47 of the 107 wide models answered, none against the competition. Of the 16 older models that ended without memory none is answered: these really use 6 GB.

**Most conditions of `frames` are never used where there are many.** Counted on 241 models: where the conditions are more gates than the step, 12% of them are ever in a cube (at most 25% predicted). So they could be made when a cube first implies them. Before that is built, a run without any conditions says what it can win at most on the models that end without memory.

The result of GitHub on `f94f273c` and the sections on `known`, on `minimize`, and on two ways to choose stood under 2026-12-27 by mistake until this evening.

## 2026-12-30

**Where bitr stands on models with wide words.** 60 s and 6 GB used, 123 models: bitr answers 48, rIC3 60 with 60 s for its IC3 and 60 s for its bounded check; 45 are the same, 15 only rIC3's, 3 only bitr's. No answers contradict each other.

**Four counts, nothing built.** Each was to show whether an idea is worth its code, and none is:

| idea | asked for | found |
| --- | --- | --- |
| conditions made when a cube implies them | few of them used: at most 25% | 12%, but without any conditions only 2 more models are answered |
| more time for the bounded check | 3 of 32 bad states | none: its search is too slow, not its share of the time |
| two estimates in turns in the bounded check | 4 of 32 alone, then 50.7 of 107 | 3, then 48 in order 0 as before |
| cheaper questions of `frames` | 8 answered between 60 and 300 s | 5, four of them `Piccolo`, and `rest` wins none of these in the judged setting |

**A lesson about ablations.** One run of rIC3 without its parent lemmas asked eleven times the questions, which looked like the reason why it proves `Piccolo` and bitr does not. Over four seeds the difference is gone: with and without it asks sometimes 5,000 and sometimes 50,000. Other tools have to be run in several orders as well.

**27 of 86 large models are proved, in 5 s by the median.** These are the properties of the processor `cv32e40x`, files of 1.6 million lines that bitr could not read until yesterday. In the competition, with 16 cores, no tool answers more than 13 of the 86 within 60 s, and none one that bitr does not; with an hour rIC3 answers 60. The machines differ, but on this family bitr is not behind in a minute. What counts there is that gates are made only of what the property depends on.
