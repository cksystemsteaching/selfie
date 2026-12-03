# What is Intelligence?

An animated lecture for undergraduate and graduate students **in any field**, built from basic
principles of computer science. Self-contained: one HTML file, no build step, no network access,
no dependencies. It plans out at just under **an hour** — and it is not pinned to that: the
clock counts down whatever the per-slide budget adds up to, so slides can be added or cut without
anything else needing to be rebalanced. For a shorter slot, see the cut list below.

By Christoph Kirsch — University of Salzburg, Austria, and Czech Technical University in Prague,
Czechia. The talk is a collaborative effort with **Leoni Brand**, **Eva Jonas**, **Julius Möller** and
**Stefan Reiß** of the Department of Psychology at the University of Salzburg, who inspired and
encouraged its framing: address everyone affected by AI, and do it by academic grounding rather than
by repeating the booming and the dooming. Slide 2 says the same to the room. Two companion decks share
its visual system: [What is Selfie?](../what-is-selfie/) explains the system named on the closing
slide, and [What is Computer Science?](../what-is-computer-science/) is this argument shortened to a
definition of the subject, with selfie in the middle of it as the specimen.

**Give or watch the talk:** <https://selfie.cs.uni-salzburg.at/intelligence/> — or open `index.html`
in any modern browser. Either way, press <kbd>→</kbd> to begin.

**Read it offline:**
[what-is-intelligence.pdf](https://selfie.cs.uni-salzburg.at/presentations/what-is-intelligence/what-is-intelligence.pdf)
— one page per slide, every build step shown, every figure drawn, in the light theme. It is a
rendering of `index.html` and nothing else: `index.html?print` lays the deck out as pages in any
browser, `./make-pdf.sh` drives headless Chrome over that, and a workflow reruns it whenever the
deck changes on `main`, so the two cannot drift. `THEME=dark ./make-pdf.sh` gives the projector
version — every figure paints its own panel in print, because Chrome prints a canvas onto white
whatever the CSS behind it says, and `?theme=` refreshes the canvas palette before the pages are
laid out. The PDF has no speaker notes — those are in the deck, on <kbd>n</kbd>.

Sync is tracked against the source, not the output: each build records the hash of `index.html` in
`what-is-intelligence.pdf.sha`, and `./make-pdf.sh --check` compares it. That is deliberate — Chrome
does not render deterministically, and a Linux runner resolves the font stack differently from a
Mac, so comparing PDF bytes would report a change on every run and commit noise forever. The hash
answers the only question that matters: was this PDF built from the deck as it stands?

This directory lives under `docs/`, which is what GitHub Pages publishes, so the deck is served as a
live page rather than as source. A raw GitHub link will not work: raw files are sent as `text/plain`
and the browser shows the markup.

## The argument

The talk turns on one distinction — **proof versus truth**, **syntax versus semantics**, **notation
versus meaning** — and on the self-reference that shows up whenever a language becomes expressive
enough to describe itself.

It answers its own title like this:

> Intelligence is developing new formal languages — or at least new properties in existing ones —
> which requires discovering and understanding promising **unproven** truth. New languages and properties
> let us ask new questions about that truth, and then answer them in proofs. Forever.

Which splits into the two halves of a university education: *developing the skills to answer*
questions (undergraduate) and *learning to choose the questions* (graduate). And it is why studying a
field in depth remains the point, regardless of how good AI gets: depth is the organ you find
promising unproven truth with, and no theorem, tool, or model hands you that step.

Every apparently negative result in the deck is turned over and shown as a positive one — a limit
that opens unbounded room for innovation rather than closing it. Each of the five gets the same
two-column treatment: **what it forbids** / **what it opens**.

## Structure

| Part | Title | Slides | Plan |
|---|---|---|---|
| 0 | Prologue — disclosure, acknowledgement, the question, the short answer up front | 1–5 | 3:51 |
| I | Vastness — orders of magnitude, units, bits, state spaces, why bugs are geometry | 6–15 | 8:06 |
| II | Infinity — countability, the diagonal twice over, meaning outnumbers notation | 16–26 | 9:06 |
| III | Self-Reference — syntax/semantics, Gödelisierung, incompleteness, halting, universality, Rice, law | 27–38 | 10:42 |
| IV | Cost — decidable ≠ doable, NP-completeness, Landauer's energy floor | 39–44 | 4:36 |
| V | Everywhere — biology, the self-copying machine, geometry, mind, and the notations that made every field | 45–50 | 5:12 |
| VI | Machines — what today's AI is, where world models take it, what neither escapes; outlook on meaning, self-models, reflection and substrate | 51–60 | 7:51 |
| VII | Practice — six habits, the definition, depth, humour, Goethe | 61–72 | 10:15 |

72 slides; the per-slide budget in `data-mins` adds up to **59:39**, and that is what the clock counts
down — it is read off the deck at load, not written into it. Press <kbd>t</kbd> to start the clock;
it turns amber if you are a minute behind the plan and rose if you are three behind.

**Every field in the room.** The audience is undergraduates and graduates from anywhere, so no
discipline is left as a name-check. Biology gets a worked mechanism (47). Law gets the penumbra and
Gödel's constitutional loophole (36). Mathematics and physics get the parallel postulate, and
chemistry rides along on the same slide, since Mendeleev's gaps and Dirac's positron are the same
move as Riemann's geometry (48). Psychology opens the talk — operational definitions are why "is it
intelligent?" is badly posed (3) — and gets its own slide later (49). Medicine's surrogate-endpoint
disaster is on the metrics slide (44), art's linear perspective on the pattern table (50). The rule
each of them follows is the one the DNA slide set: the example has to be a mechanism or a puzzle a
non-specialist can follow in fifteen seconds, whose general lesson is the thesis of the talk. The
specialist gets recognition; nobody else gets lost.

Part I opens with four slides on **size** before any computing happens: a map of the whole axis the
talk lives on (small → vast → countable → uncountable), a million/billion/trillion seconds as anchors,
the prefixes for bytes and hertz, and the two meanings of "kilo". They are there because every later
number — 10<sup>80</sup>, 2<sup>266</sup>, a 20-billion-digit state count — is unreadable to anyone
who has not first practised turning an exponent into a picture. The last of them also lands the
thesis in miniature: "GB" is one notation with two meanings, and the notation does not say which.

Part II states the claim once (slide 19) and then earns it slowly. Slide 20 makes the objects
concrete — a subset of ℕ *is* an infinite answer sheet, and the figure shows the empty set, its
opposite, the evens, the primes, `{3}` and one with no name at all. Slides 21 and 22 then run
Cantor's argument twice, in full, on two different kinds of object: once on subsets, building
`D = { n : n is not in Sn }` column by column, and once on decimal expansions, including the
trailing-nines patch that most popular accounts leave out. Slide 23 hands over the density picture —
between any two reals there is another, so there is no *next* one — together with the reason not to
trust it: the fractions are dense too, and they can be listed. Only the diagonal separates the cases.

Part III does not end on the bad news. Slide 34 turns the halting proof over: the move that produced
the contradiction — a machine handed a description of a machine — is the identical move that produces
the computer, and Turing published both in 1936. The figure sets three machines that each *are* their
job against one machine that becomes any of them, because the job now arrives on the tape as data;
on the last step the tape holds `<U>`, and the machine is handed its own description. **Universality**
is stated in the room's own terms: nobody here owns a calculator, a typewriter, a map and a record
player, because they own one object that becomes any of those when handed a description. Self-
reference is the positive force here, not the destructive one, and the two readings are the same
sentence. The slide also sets up Rice on the next page — a machine that can be any machine can have
any behaviour, so there is nothing general left to decide.

Part V closes its biology stretch on the machine that builds itself (slide 47). The figure runs von
Neumann's architecture as a cell runs it: one strand, a **DNA polymerase** head that duplicates it
letter by letter without ever interpreting it, and a **ribosome** head that *executes* the same
letters three at a time. Interpreter is meant in its strong sense here, the sense in which a 3D
printer is one — description in, object out, not a reading of the description — and among the
objects it prints are the polymerase and the ribosome. Both heads keep cycling so the process is
visibly running rather than sitting finished. Two things to say out loud. Why the architecture needs
*two* tools: interpret the description only and the offspring inherits machinery but no description,
so it could never reproduce in turn; copy it only and there is a text with nothing to run it —
reproduction needs one string used both ways, as instructions and as inert data, which is this
lecture's distinction, four billion years old. And what the ribosome *is*: one machine that prints
any protein because which protein is data on the strand, which makes it slide 34's `U` built out of
chemistry. Turing did not invent universality. He noticed it.

Slide 48 does the same job for mathematics, physics and chemistry at once. Euclid's fifth postulate
resisted proof for two thousand years because it was *independent* — a choice, not a fact — and
Bolyai and Lobachevsky got out by changing it rather than proving it. The figure asks one question
in three panels: through a point beside a line, how many parallels? One, none, or many, and the only
thing to see is whether the candidates touch the given line. Then the payoff, which is the reason
this slide is not a digression: Riemann built the curved-space machinery in 1854 for nothing in
particular and Einstein could not have written relativity without it; Mendeleev left holes in his
table and named elements nobody had seen; Dirac's equation had a solution nobody wanted and the
positron turned up in 1932. Three times, a notation described something before anyone had seen it.

Slide 49 is psychology's turn, and it reads the mind as a computer scientist reads any machine: bounded
in **space** and in **time**, and getting past both the same way the rest of the talk does. The mechanism
is a demo the room runs on itself. Thirteen letters — `F B I C I A N A S A U S B` — are shown once and
nobody can repeat them; the same thirteen letters in the same order, shown as `FBI CIA NASA USB`,
everybody can. Nothing on the page changed, so the difference is entirely in the reader: a chunk is a
symbol of a language you already own, and the gain came from the meaning side. The three cards then
name the bounds and the way out. Space: Miller's seven, Cowan's four, a hardware constant that never
grows — but a chess master shown a real position for five seconds puts nearly every piece back and,
shown a random board, is barely better than a beginner (Chase & Simon 1973): same registers, tens of
thousands more patterns to point them at, which is what slide 67 means by depth. Time: Kahneman's two
systems as a lookup against a derivation — System 1 returns a stored answer that is cheap and only
plausible, System 2 computes one that is slow and checkable, Part IV's cost problem inside one head and
Part VI's plausible-versus-provable split a few slides early. Way out: Piaget's accommodation, where the
input will not fit and the language itself has to change, is the definition at the end of the talk run
by a child; Harnad's symbol grounding is the other half and returns in Part VI. The lead lands it: the
four slots never grow, what grows is what one slot can mean.

Part VI shows rather than states. Slide 52 runs an LLM as a mechanism — context chips, a reserved
slot for the next token, the weights, a bar chart of candidates, one sample taken, and a feedback
path carrying the answer back round as the next question. Slide 53 draws plausible, provable and
true as three regions: provable strictly inside true (the Gödel gap, labelled), plausible
overlapping true and sticking out of it, and that crescent — plausible and not true — is what a
hallucination is. Slide 54 draws the two routes to the same world: the long way through a transcript
of it, the short way straight at it, which is the efficiency argument as a picture — and then a
dashed border around the whole figure, because every box in it is inside the thing being modelled.
All three used to carry that content as prose.

Part VI then ends on an **outlook**: four slides (57–60) that take the talk's own tools one step past
what is settled, towards consciousness, without claiming to arrive. They exist because the question
"is it conscious?" is the one the room asks in the corridor, and slide 62 calls it badly posed — the
outlook says *why* it is badly posed and what would change that, so the claim on slide 62 is earned
rather than asserted. The thread through all four is **self-reference**, reaching one level deeper
each time.

Slide 57 turns Part II back on itself: Skolem (1922) showed that the very rules that prove the reals
uncountable also hold in a world that can be listed, so the notation cannot tell which world it is
about; Putnam (1980) drew the conclusion that no theory fixes its own meaning, which makes grounding —
Harnad, world models — forced rather than merely useful. The figure puts the rules in one ochre box
with two worlds under it, both marked "fits": the cyan line it was meant for, and an ochre world of
dots whose numbering 1, 2, 3, … is drawn *outside* its border. The step to say out loud is that a
numbering is itself a thing, a table of pairs, and that table is not among the smaller world's things
— which is why "no list" is still true inside it (the notes have a phone-book image). The last step
pins the line by an arrow from outside: contact with the world.

Slide 58 extends the dashed border of slide 54's world-model figure: a planner must model itself, the
diagonal makes every self-model coarser than the world-model and the regress stop early, and that
simplified self-model is where the leading theories place consciousness (Baars, Rosenthal, Graziano)
— with the catch, from slide 55, that such a system would report being conscious whether or not it is.

Slide 59 is what a system can do instead of holding a copy of itself: trust itself one level up,
forever. Gödel II says no system proves its own consistency, so add it as an axiom and repeat, into
the transfinite — Turing's ordinal logics (1939), Feferman's progressions (1962). Every level vouches
for the one below and is incomplete in turn; along the right path the climb reaches every truth of the
simplest kind, but which paths are right is not mechanical. The incompleteness moved rather than went
away, to *choosing the next language*: the definition on slide 66, proved in 1939. The figure is the
tower of theories with "vouches" arrows pointing down, a fork marked "which path? not mechanical", and
a dashed top marked "unvouched". The resemblance to higher-order theories of consciousness is stated
and fenced: the shape matches, including their regress, but it models knowing oneself, not
experiencing.

Slide 60 gathers the rungs into one ladder and takes the last step. A sentence about itself (Gödel), a
program running its own description (Turing; selfie), a theory vouching for itself (slide 59) — each a
loop of self-reference over hardware that stays fixed underneath. The fourth rung is von Neumann's
cell from slide 47: a description that builds its own interpreter, so the loop goes through the
hardware and the hardware/software line stops existing. Kleene's recursion theorem (1938) is the
same diagonal in computability, which makes the ladder one construction in logic, software and matter
rather than a metaphor. The figure draws the line, three loops of growing depth above it, and the
fourth loop crossing it as the line fades. The hypothesis, labelled as one on the slide: on the
biological view (Maturana & Varela, Seth, Hinton's mortal computation) consciousness sits where a
self-model and self-production coincide, and the contact that pins meaning (slide 57) is the system's
own staying alive. Functionalism and IIT, the opposing answers, are in the notes. Its lead hands over
to Part VII: consciousness is where Euclid's fifth was before Bolyai — a truth, perhaps, waiting for its
notation.

**Running long?** These three are self-contained and can be dropped without breaking the argument,
buying 2:21: slide 17 (pairing ℕ ↔ evens), 24 (Cantor's theorem in general form), 64 (bridges and
aviation). If you need another two minutes, the two field interludes — 36 (law) and 48 (geometry) —
are written to be liftable: the argument does not depend on either, and which one you keep should
depend on who is in the room. The four outlook slides (57–60) come out as a block for 3:54 if the
room came for the practical answer only; slide 62 then loses its callback but nothing else breaks.
Do not cut 19, 21, 22, 25, 31, 33, 34, 47, 65–67 — they carry the thesis. (The Borges interlude that
used to sit at the end of Part I was cut to make room for the outlook; it is in git history.)

## Keys

| | |
|---|---|
| <kbd>→</kbd> <kbd>space</kbd> | next build step, then next slide |
| <kbd>←</kbd> | back |
| <kbd>↓</kbd> <kbd>↑</kbd> | next / previous slide, skipping build steps |
| <kbd>home</kbd> <kbd>end</kbd> | first / last slide |
| <kbd>n</kbd> | speaker notes (every slide has them) |
| <kbd>t</kbd> / <kbd>r</kbd> | start-pause / reset the clock |
| <kbd>d</kbd> | light / dark |
| <kbd>?</kbd> | key list |

Clicking the right 78% of the slide advances, the left 22% goes back — usable from a tablet or a
phone with no keyboard.

## The numbers, and where they come from

Every figure quoted on a slide, so it can be defended from the floor:

- **A million, a billion, a trillion seconds.** 10⁶ s = 11.6 days; 10⁹ s = 31.7 years; 10¹² s =
  31,688 years. The Chauvet cave paintings are radiocarbon-dated to roughly 32,000 years — so a
  trillion seconds ago is, near enough, someone at work on that wall.
- **The map.** Grains of sand on Earth ≈ 7.5 × 10¹⁸ (Gwynne's beach-sand estimate); atoms in the
  Earth ≈ 1.3 × 10⁵⁰; atoms in the observable universe ≈ 10⁸⁰. People alive today ≈ 8.2 × 10⁹,
  which is the 10¹⁰ mark on the Part I ruler.
- **Prefixes.** kilo/mega/giga/tera = 10³/10⁶/10⁹/10¹². One byte holds one character, so 1 MB is a
  500-page book of plain text — hence a novel, a thousand novels, a million novels. Hearing tops out
  near 20 kHz; the IBM PC (1981) ran at 4.77 MHz; laptop clocks and Wi-Fi sit in the low gigahertz;
  infrared light is terahertz.
- **The nanosecond.** At 1 GHz one cycle is 10⁻⁹ s, in which light covers 29.98 cm — the length of
  wire Grace Hopper handed out in lectures so an audience could hold one.
- **Base 2 against base 10.** KiB/MiB/GiB/TiB = 2¹⁰/2²⁰/2³⁰/2⁴⁰ (IEC 60027-2, 1998). The drift over
  the base-ten prefix compounds: +2.4%, +4.9%, +7.4%, +10.0%, and +12.6% at peta. A "1 TB" disk is
  10¹² bytes = 931 GiB. Memory is sold in powers of two, which is why the 8 GB phone on slide 13 is
  8 GiB exactly.
- **266 bits > the observable universe.** 2²⁶⁶ ≈ 1.19 × 10⁸⁰; ordinary-matter atom count ≈ 10⁸⁰.
  296 bits (37 bytes) passes the ~10⁸⁹ photon count.
- **8 GB of RAM.** 8 GiB = 68,719,476,736 bits, so 2^68,719,476,736 states — a decimal number with
  20,686,623,784 digits (× log₁₀2). At 3,000 digits a page that is 6.9 M pages, ~13,800 books of 500
  pages, ~400 m of shelf.
- **Testing coverage.** 10⁹ states/second × 13.8 Gyr ≈ 4.4 × 10²⁶ ≈ 2⁸⁸ states examined.
- **SAT.** 2¹⁰⁰ ≈ 1.3 × 10³⁰; at 10⁹ checks/second, ~4 × 10¹³ years.
- **Landauer limit.** kT ln 2 ≈ 2.87 × 10⁻²¹ J at 300 K. Brute-forcing 2²⁶⁶ erasures ≈ 3.4 × 10⁵⁹ J;
  the Sun's whole-lifetime output ≈ 1.2 × 10⁴⁴ J, hence the ~10¹⁵ multiplier. Human brain ≈ 20 W.
- **Biology.** Human genome ≈ 3.2 × 10⁹ base pairs × 2 bits ≈ 800 MB; 64 codons → 20 amino acids +
  stop; Levinthal's paradox ≈ 10³⁰⁰ conformations folding in milliseconds.
- **Games.** Chess ≈ 10⁴⁴ legal positions, Go ≈ 10¹⁷⁰.

Sources cited on the slides: Cantor 1891, Russell 1901, Gödel 1931, Tarski 1936, Turing 1936, Rice
1953, Cook 1971, Karp 1972, Levin 1973; Shannon 1948, Landauer 1961, Bremermann 1962, von Neumann
1948/1966; Frege 1892, Wittgenstein 1921/1953, Korzybski 1931, Miller 1956, Chomsky 1957, Wigner
1960, Levinthal 1969, Chase & Simon 1973, Goodhart 1975, Harnad 1990, Cowan 2001, Kahneman 2011,
Jumper et al. 2021; Löwenheim 1915, Skolem 1922, Kleene 1938, Turing 1939, Feferman 1962, Maturana & Varela
1980, Putnam 1980, Baars 1988, Tononi 2004, Rosenthal 2005, Graziano 2013, Chalmers 2018, Seth 2021,
Hinton 2022; Borges 1941,
Hofstadter 1979, Dijkstra 1969/1984, Knuth 1977, Chaitin on randomness; Pacioli 1494, Guido d'Arezzo
c. 1025, Mendeleev 1869, Grace Hopper's nanosecond.

## For the computer scientists only

Two slides carry a marked aside for the small CS subset of the audience — selfie as Gödelisierung you
can run in a terminal (a compiler that compiles itself, an emulator that executes itself), and
monster/rotor as the syntax→semantics bridge that runs straight into NP-completeness on a laptop.
They are visually flagged as asides so the rest of the room knows they were not the intended target.

## Design notes

The visual system is a drafting table: deep ink-navy ground with a fine plotter grid, and two accents
that carry the argument rather than decorate it — **ochre for syntax** (finite, countable, notation)
and **drafting cyan for semantics** (infinite, uncountable, meaning), with madder rose reserved for
the moment a contradiction lands. The typography makes the same distinction: an old-style serif for
meaning, monospace for notation.

The code is taught rather than assumed. Slide 1 names it in the two colours themselves — *proof,
notation, syntax* in ochre, *truth, meaning, semantics* in cyan — and from there the words **proof**
and **truth** carry their colour wherever the distinction is doing work: the short answer (4), the
result everything hangs on (25), both Gödel slides (31, 32), the definition (66). Note that rose is
*not* the truth colour and must not become one: the whole talk is about telling proof, truth and
contradiction apart, so contradiction needs an ink of its own.

Both themes are designed; the viewer's system preference or the <kbd>d</kbd> key selects one.
Everything is sized from a single unit (`--u` = deck width ⁄ 100) so the 16:9 stage scales to any
projector, and all twenty-eight figures are drawn on canvas at whatever size they are given. Animation is
suppressed under `prefers-reduced-motion`, where every build step shows at once.

Two guards keep text off text on machines whose font stacks resolve differently from the author's.
At load, `autofit()` measures each slide and, for any whose content would run past its bottom padding
onto the progress bar, scales that slide's unit down until it fits — a pure scale, so nothing
re-wraps. On canvas, every label is drawn with bounds it may not leave: too wide a string is shrunk
and nudged rather than allowed to run off the figure or onto its caption.
