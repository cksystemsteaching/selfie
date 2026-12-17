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
