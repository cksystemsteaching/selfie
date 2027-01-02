# Copyright (c) the Selfie Project authors. All rights reserved.
# Please see the AUTHORS file for details. Use of this source code is governed
# by a BSD license that can be found in the LICENSE file.

# Selfie is a project of the Computational Systems Group at the Department of
# Computer Sciences of the University of Salzburg in Austria. For further
# information and code please refer to:

# selfie.cs.uni-salzburg.at

# This is the Makefile of the selfie system.

# Compiler flags
CFLAGS := -Wall -Wextra -O3 -D'uint64_t=unsigned long'

# Bootstrap selfie.c into selfie executable
selfie: selfie.c
	$(CC) $(CFLAGS) $< -o $@

# 32-bit compiler flags
32-BIT-CFLAGS := -Wall -Wextra -Wno-builtin-declaration-mismatch -O3 -m32 -D'uint64_t=unsigned long'

# Bootstrap selfie.c into 32-bit selfie executable, requires 32-bit compiler support
selfie-32: selfie.c
	$(CC) $(32-BIT-CFLAGS) $< -o $@

# Compile *.c including selfie.c into RISC-U *.m executable
%.m: %.c selfie
	./selfie -c $< -o $@

# Compile *.c including selfie.c into RISC-U *.s assembly
%.s: %.c selfie
	./selfie -c $< -s $@

# Generate selfie library as selfie.h
selfie.h: selfie.c
	sed 's/main(/selfie_main(/' selfie.c > selfie.h

# Generate selfie library with gc interface as selfie-gc.h
selfie-gc.h: selfie.c
	sed 's/gc_init(uint64_t\* context) {/gc_init_deleted(uint64_t\* context) {/' selfie.c > selfie-gc-intermediate.h
	sed 's/allocate_memory(uint64_t\* context, uint64_t size) {/allocate_memory_deleted(uint64_t\* context, uint64_t size) {/' selfie-gc-intermediate.h > selfie-gc.h
	sed 's/mark_block(uint64_t\* context, uint64_t address) {/mark_block_deleted(uint64_t\* context, uint64_t address) {/' selfie-gc.h > selfie-gc-intermediate.h
	sed 's/sweep(uint64_t\* context) {/sweep_deleted(uint64_t\* context) {/' selfie-gc-intermediate.h > selfie-gc.h
	sed 's/allocate_context() {/allocate_context_deleted() {/' selfie-gc.h > selfie-gc-intermediate.h
	mv selfie-gc-intermediate.h selfie-gc.h

# Generate selfie library with gc interface as selfie-gc-nomain.h
selfie-gc-nomain.h: selfie-gc.h
	sed 's/main(/selfie_main(/' selfie-gc.h > selfie-gc-nomain.h

# Consider these targets as targets, not files
.PHONY: self self-self self-self-check 64-to-32-bit \
		whitespace quine escape debug replay \
		emu emu-emu emu-emu-emu emu-vmm-emu os-emu os-vmm-emu overhead \
		self-emu self-os-emu self-os-vmm-emu min mob \
		gib gclib giblib gclibtest boehmgc cache less

# Run less that only requires standard tools and is not too slow
less: self self-self self-self-check 64-to-32-bit \
		whitespace quine escape debug replay \
		emu emu-emu emu-vmm-emu os-emu os-vmm-emu \
		self-emu self-os-emu self-os-vmm-emu min mob \
		gib gclib giblib gclibtest boehmgc cache

# Self-compile selfie
self: selfie
	./selfie -c selfie.c

# Self-self-compile selfie
self-self: selfie
	./selfie -c selfie.c -m 3 -c selfie.c

# Self-self-compile selfie and check fixed point of self-compilation
self-self-check: selfie
	./selfie -c selfie.c -o selfie0.m -s selfie0.s -m 3 -c selfie.c -o selfie1.m -s selfie1.s
	diff -q selfie0.m selfie1.m
	diff -q selfie0.s selfie1.s

# Self-self-compile selfie from 64-bit system to 32-bit target and check fixed point of self-compilation
64-to-32-bit: selfie
	./selfie -m32 -c selfie.c -o selfie-64-2-32.m -s selfie-64-2-32.s -m 4 -c selfie.c -o selfie-64-2-32-2-32.m -s selfie-64-2-32-2-32.s
	diff -q selfie-64-2-32.m selfie-64-2-32-2-32.m
	diff -q selfie-64-2-32.s selfie-64-2-32-2-32.s

# Compile Hello World! program and identical but minified version
whitespace: selfie
	./selfie -c examples/hello-world.c -o examples/hello-world.m -s examples/hello-world.s \
	         -c examples/hello-world-minified.c -o examples/hello-world-minified.m -s examples/hello-world-minified.s
	diff -q examples/hello-world.m examples/hello-world-minified.m
	diff -q examples/hello-world.s examples/hello-world-minified.s
	./selfie -l examples/hello-world.m -m 1

# Compile and run quine and compare its output to itself
quine: selfie selfie.h
	./selfie -c selfie.h examples/quine.c -m 1 | sed '/selfie/d' | awk '/./' | diff --strip-trailing-cr examples/quine.c -

# Demonstrate available escape sequences
escape: selfie
	./selfie -c examples/escape.c -m 1

# Run debugger
debug: selfie
	./selfie -c examples/pointer.c -d 1

# Run replay engine
replay: selfie
	./selfie -c examples/division-by-zero.c -r 1

# Run selfie on emulator
emu: selfie selfie.m
	./selfie -l selfie.m -m 1

# Run selfie on emulator on emulator
emu-emu: selfie selfie.m
	./selfie -l selfie.m -m 3 -l selfie.m -m 1

# Run selfie on emulator on emulator on emulator, warning: slow!
emu-emu-emu: selfie selfie.m
	./selfie -l selfie.m -m 5 -l selfie.m -m 3 -l selfie.m -m 1

# Run selfie on emulator on hypervisor on emulator
emu-vmm-emu: selfie selfie.m
	./selfie -l selfie.m -m 4 -l selfie.m -y 3 -l selfie.m -m 1

# Run selfie on os on emulator
os-emu: selfie selfie.m
	./selfie -l selfie.m -m 2 -l selfie.m -y 1

# Run selfie on os on hypervisor on emulator
os-vmm-emu: selfie selfie.m
	./selfie -l selfie.m -m 3 -l selfie.m -y 2 -l selfie.m -y 1

# Determine overhead of timer interrupts and context switching
overhead: selfie selfie.m
	./selfie -l selfie.m -m 2 -l selfie.m -c examples/overhead.c -y 1

# Self-compile on emulator
self-emu: selfie selfie.m selfie.s
	./selfie -l selfie.m -m 3 -c selfie.c -o selfie-emu.m -s selfie-emu.s
	diff -q selfie.m selfie-emu.m
	diff -q selfie.s selfie-emu.s

# Self-compile on os on emulator
self-os-emu: selfie selfie.m selfie.s
	./selfie -l selfie.m -m 4 -l selfie.m -y 3 -c selfie.c -o selfie-os.m -s selfie-os.s
	diff -q selfie.m selfie-os.m
	diff -q selfie.s selfie-os.s

# Self-compile on os on hypervisor
self-os-vmm-emu: selfie selfie.m selfie.s
	./selfie -l selfie.m -m 5 -l selfie.m -y 4 -l selfie.m -y 3 -c selfie.c -o selfie-vmm.m -s selfie-vmm.s
	diff -q selfie.m selfie-vmm.m
	diff -q selfie.s selfie-vmm.s

# Self-compile on os on hypervisor on fully mapped virtual memory
min: selfie selfie.m selfie.s
	./selfie -l selfie.m -min 4 -l selfie.m -y 4 -l selfie.m -y 3 -c selfie.c -o selfie-min.m -s selfie-min.s
	diff -q selfie.m selfie-min.m
	diff -q selfie.s selfie-min.s

# Run mobster, the emulator without pager
mob: selfie
	./selfie -c -mob 1

# Self-compile with garbage collector in mipster
gib: selfie selfie.m selfie.s
	./selfie -l selfie.m -gc -m 1 -c selfie.c -o selfie-gib.m -s selfie-gib.s
	diff -q selfie.m selfie-gib.m
	diff -q selfie.s selfie-gib.s

# Self-compile with garbage collector in hypster
hyb: selfie selfie.m selfie.s
	./selfie -l selfie.m -m 3 -l selfie.m -gc -y 1 -c selfie.c -o selfie-hyb.m -s selfie-hyb.s
	diff -q selfie.m selfie-hyb.m
	diff -q selfie.s selfie-hyb.s

# Self-self-compile with garbage collector as library
gclib: selfie selfie.h selfie.m selfie.s tools/gc-lib.c
	./selfie -gc -c selfie.h tools/gc-lib.c -m 3 -c selfie.c -o selfie-gclib.m -s selfie-gclib.s
	diff -q selfie.m selfie-gclib.m
	diff -q selfie.s selfie-gclib.s

# Self-self-compile with self-collecting garbage collectors
giblib: selfie selfie.h selfie.m selfie.s tools/gc-lib.c
	./selfie -gc -c selfie.h tools/gc-lib.c -gc -m 3 -nr -c selfie.c -o selfie-giblib.m -s selfie-giblib.s
	diff -q selfie.m selfie-giblib.m
	diff -q selfie.s selfie-giblib.s

# Test garbage collector as library
gclibtest: selfie selfie.h examples/gc/gc-test.c
	./selfie -gc -c selfie.h examples/gc/gc-test.c -m 1

# Self-self-compile with Boehm garbage collector
boehmgc: selfie selfie-gc.h selfie-gc-nomain.h tools/boehm-gc.c tools/gc-lib.c examples/gc/boehm-gc-test.c
	./selfie -c selfie-gc.h tools/boehm-gc.c -o selfie-boehm-gc.m -gc -m 2 -c selfie-gc.h tools/boehm-gc.c -gc -m 1
	./selfie -l selfie-boehm-gc.m -m 6 -l selfie-boehm-gc.m -gc -y 2 -c selfie-gc.h tools/boehm-gc.c -gc -m 2
	./selfie -gc -c selfie-gc-nomain.h tools/boehm-gc.c tools/gc-lib.c -m 3 -c selfie.c -gc -m 1
	./selfie -gc -c selfie-gc-nomain.h tools/boehm-gc.c tools/gc-lib.c -gc -m 3 -nr -c selfie.c -gc -m 1
	./selfie -gc -c selfie-gc-nomain.h tools/boehm-gc.c examples/gc/boehm-gc-test.c -m 1

# Self-compile with L1 cache and test L1 data cache
cache: selfie selfie.m selfie.s examples/cache/dcache-access-[01].c
	./selfie -l selfie.m -L1 2 -c selfie.c -o selfie-L1.m -s selfie-L1.s
	diff -q selfie.m selfie-L1.m
	diff -q selfie.s selfie-L1.s
	./selfie -c examples/cache/dcache-access-0.c -L1 32
	./selfie -c examples/cache/dcache-access-1.c -L1 32

# Consider these targets as targets, not files
.PHONY: sat brr bzz mon smt beat beator-btor2 rot synthesize rotor-btor2 btor2 more all

# Run more that only requires standard tools and is not too slow
more: sat brr bzz mon smt beat beator-btor2 rot synthesize rotor-btor2 trust reversible

# Run all that only requires standard tools and is not too slow
all: less more

# Compile babysat.c with selfie.h as library into babysat executable
babysat: tools/babysat.c selfie.h
	$(CC) $(CFLAGS) --include selfie.h $< -o $@

# Run babysat, the naive SAT solver, natively and as RISC-U executable
sat: babysat selfie selfie.h
	./babysat examples/sat/rivest.cnf
	./selfie -c selfie.h tools/babysat.c -m 1 examples/sat/rivest.cnf

# Compile buzzr.c with selfie.h as library into buzzr executable
buzzr: tools/buzzr.c selfie.h
	$(CC) $(CFLAGS) --include selfie.h $< -o $@

# Run buzzr, the symbolic execution engine, natively and as RISC-U executable on itself
brr: buzzr selfie.h selfie
	./buzzr -c selfie.h tools/buzzr.c - 1
	./selfie -c selfie.h tools/buzzr.c -m 2 -c selfie.h tools/buzzr.c - 1

# Prevent make from deleting intermediate target buzzr
.SECONDARY: buzzr

# Buzz *-35.c and *-10.c files
%-35.bzz: %-35.c buzzr
	./buzzr -c $< - 10
%-10.bzz: %-10.c buzzr
	./buzzr -c $< - 10

# Gather symbolic execution example files as .bzz files
bzz-1 := $(patsubst %.c,%.bzz,$(wildcard examples/symbolic/*-1-*.c))
bzz-2 := $(patsubst %.c,%.bzz,$(wildcard examples/symbolic/*-2-*.c))
bzz-3 := $(patsubst %.c,%.bzz,$(wildcard examples/symbolic/*-3-*.c))

# Run buzzr on *.c files in symbolic folder
bzz: $(bzz-1) $(bzz-2) $(bzz-3)

# Compile monster.c with selfie.h as library into monster executable
monster: tools/monster.c selfie.h
	$(CC) $(CFLAGS) --include selfie.h $< -o $@

# Run monster, the symbolic execution engine, natively and as RISC-U executable on itself
mon: monster selfie.h selfie
	./monster -c selfie.h tools/monster.c - 0 10
	./selfie -c selfie.h tools/monster.c -m 3 -c selfie.h tools/monster.c - 0 10
# output differs slightly because of different filenames

# Prevent make from deleting intermediate target monster
.SECONDARY: monster

# Translate *-35.c and *-10.c files into SMT-LIB model
%-35.smt: %-35.c monster
	./monster -c $< - 0 35 --merge-enabled
%-10.smt: %-10.c monster
	./monster -c $< - 0 10 --merge-enabled

# Gather symbolic execution example files as .smt files
smts-1 := $(patsubst %.c,%.smt,$(wildcard examples/symbolic/*-1-*.c))
smts-2 := $(patsubst %.c,%.smt,$(wildcard examples/symbolic/*-2-*.c))
smts-3 := $(patsubst %.c,%.smt,$(wildcard examples/symbolic/*-3-*.c))

# Run monster on *.c files in symbolic folder
smt: $(smts-1) $(smts-2) $(smts-3)

# Compile beator.c with selfie.h as library into beator executable
beator: tools/beator.c selfie.h
	$(CC) $(CFLAGS) --include selfie.h $< -o $@

# Run beator, the RISC-U symbolic model generator, natively on itself and as RISC-U executable
beat: beator selfie.h selfie
	./beator -c selfie.h tools/beator.c - 0 --check-block-access
	./selfie -c selfie.h tools/beator.c -m 1
# RISC-U executable also works on itself but output differs slightly
# because of different filenames and values of a6 register

# Prevent make from deleting intermediate target beator
.SECONDARY: beator

# Translate *.c including selfie.c into BTOR2 model using beator
%-beaten.btor2: %.c beator
	./beator -c $< - 0 --check-block-access

# Gather symbolic execution example files as .btor2 files generated by beator
beators := $(patsubst %.c,%-beaten.btor2,$(wildcard examples/symbolic/*.c))

# Run beator on *.c files in symbolic folder and even on selfie
beator-btor2: $(beators) selfie-beaten.btor2

# Compile rotor.c with selfie.h and btor2.h as libraries into rotor executable
rotor: tools/rotor.c tools/btor2.h selfie.h
	$(CC) $(CFLAGS) --include selfie.h --include tools/btor2.h $< -o $@

# Invoke rotor with arguments in arch and rotor variables
arch = -m64
rotor = 0

# Run rotor, the RISC-V symbolic model generator, natively on itself and as RISC-U executable
rot: rotor selfie.h selfie
	./rotor -c selfie.h tools/btor2.h tools/rotor.c - $(rotor)
	./selfie -c selfie.h tools/btor2.h tools/rotor.c -m 1
# RISC-U executable also works on itself but output differs slightly
# because of different filenames and values of a6 register

# Prevent make from deleting intermediate target rotor
.SECONDARY: rotor

# Translate *.c including selfie.c into BTOR2 model using rotor
%-rotorized.btor2: %.c rotor
	./rotor $(arch) -c $< - $(rotor)

# Run rotor to generate 64-bit RISC-V machine model for synthesizing exit system call wrapper
64-bit-riscv-machine-synthesize.btor2: rotor
	./rotor - $(rotor)

# Run rotor to generate 32-bit RISC-V machine model for synthesizing exit system call wrapper
32-bit-riscv-machine-synthesize.btor2: rotor
	./rotor -m32 - $(rotor)

# Run rotor to generate 64-bit and 32-bit RISC-V machine models for synthesizing exit system call wrapper
synthesize: 64-bit-riscv-machine-synthesize.btor2 32-bit-riscv-machine-synthesize.btor2

# Gather symbolic execution example files as .btor2 files generated by rotor
rotors := $(patsubst %.c,%-rotorized.btor2,$(wildcard examples/symbolic/*.c))

# Run rotor on *.c files in symbolic folder and even on selfie as well as to generate RISC-V machine models for code synthesis
rotor-btor2: $(rotors) selfie-rotorized.btor2 synthesize

# Run beator and rotor on *.c files in symbolic folder and even on selfie
btor2: beator-btor2 rotor-btor2

# Generate selfie library for riscr as selfie-riscr.h: riscr wraps the three procedures
# of the scanner and the parser that it extends by compound assignments, see tools/riscr.c
selfie-riscr.h: selfie.c
	sed -e 's/main(/selfie_main(/' \
	    -e 's/^char find_next_character() {/char selfie_find_next_character() {/' \
	    -e 's/^void get_symbol() {/void selfie_get_symbol() {/' \
	    -e 's/^void compile_assignment(char\* variable) {/void selfie_compile_assignment(char* variable) {/' \
	    -e 's/^void compile_statement() {/void selfie_compile_statement() {/' selfie.c > selfie-riscr.h

# Compile riscr.c with selfie-riscr.h as library into riscr executable
riscr: tools/riscr.c selfie-riscr.h
	$(CC) $(CFLAGS) --include selfie-riscr.h $< -o $@

# Generate riscr library as riscr.h
riscr.h: tools/riscr.c
	sed 's/main(/riscr_main(/' tools/riscr.c > riscr.h

# Compile riscr-test.c with selfie-riscr.h and riscr.h as libraries into riscr-test executable
riscr-test: tests/riscr-test.c selfie-riscr.h riscr.h
	$(CC) $(CFLAGS) --include selfie-riscr.h --include riscr.h $< -o $@

# Run riscr-test, hand-written RISC-R code executed forward and backward on riscr, natively and as RISC-U executable,
# and check that mipster refuses RISC-R binaries
rev: riscr-test selfie selfie-riscr.h riscr.h
	echo "RISC-R" | ./riscr-test tests/riscr-test.m
	echo "RISC-R" | ./selfie -c selfie-riscr.h riscr.h tests/riscr-test.c -m 64 tests/riscr-test-emu.m
	! ./selfie -l tests/riscr-test.m -m 1

# Prevent make from deleting intermediate target riscr-test
.SECONDARY: riscr-test

# Run riscr executing RISC-R code forward and backward, natively and as RISC-U executable, exit code is the first input byte plus 14
riscr-rev: riscr selfie selfie-riscr.h rev
	-echo "RISC-R" | ./riscr -l tests/riscr-test.m -rev 1
	-echo "RISC-R" | ./selfie -c selfie-riscr.h tools/riscr.c -m 16 -l tests/riscr-test.m -rev 1

# Garbage-free assignments: riscr compiles x += e, x -= e, and x ^= e without
# history. The test program exits natively, compiled by gcc, as on riscr, forward and backward; it leaves the
# history pointer where the same program without its compound assignments leaves it; the RISC-U binary that
# riscr writes translates to the same RISC-R binary, and so does riscr on mipster; what cannot be uncomputed,
# an expression that reads the variable assigned to or calls a procedure, is a syntax error
garbage-free: riscr selfie selfie-riscr.h
	$(CC) -w -D'uint64_t=unsigned long' tests/riscr-compound-test.c -o riscr-compound-test
	./riscr-compound-test; e=$$?; \
	./riscr -c tests/riscr-compound-test.c -o tests/riscr-compound-test.m -t tests/riscr-compound-test.r -rev 1 | tee riscr-compound-test.txt; \
	grep -q "with exit code $$e$$" riscr-compound-test.txt
	grep -q "initial state restored bit for bit" riscr-compound-test.txt
	grep -v "// garbage-free" tests/riscr-compound-test.c > tests/riscr-compound-base.c
	h=$$(sed -n 's/.*the history pointer of translated code, is \(.*\)/\1/p' riscr-compound-test.txt); \
	b=$$(./riscr -c tests/riscr-compound-base.c -t tests/riscr-compound-base.r -rev 1 | sed -n 's/.*the history pointer of translated code, is \(.*\)/\1/p'); \
	[ -n "$$h" ] && [ "$$h" = "$$b" ] || { echo "history pointer at $$h, without compound assignments at $$b"; exit 1; }; \
	echo "history pointer at $$h with and without compound assignments"
	./riscr -l tests/riscr-compound-test.m -t tests/riscr-compound-file.r > /dev/null
	cmp tests/riscr-compound-test.r tests/riscr-compound-file.r
	./selfie -c selfie-riscr.h tools/riscr.c -m 64 -c tests/riscr-compound-test.c -t tests/riscr-compound-file.r > /dev/null
	cmp tests/riscr-compound-test.r tests/riscr-compound-file.r
	printf 'uint64_t main() { uint64_t x; x = 1; x += x + 1; return x; }\n' > tests/riscr-compound-base.c
	./riscr -c tests/riscr-compound-base.c | grep -q "variable occurs on the right of its own compound assignment"
	printf 'uint64_t f() { return 1; }\nuint64_t main() { uint64_t x; x = 1; x -= f(); return x; }\n' > tests/riscr-compound-base.c
	./riscr -c tests/riscr-compound-base.c | grep -q "procedure call in a compound assignment"
	@echo "$@: compound assignments compute as in C and leave no history"

# Run rotor to generate the 64-bit RISC-R machine model forward and inverse, and
# check on random states that inverse after forward and forward after inverse are the identity
riscr-model: rotor
	./rotor - 0 -riscr
	./rotor - 0 -riscr -inverse
	./rotor - 0 -riscr -roundtrip 100000

# Compile bitr.c with selfie.h and btor2.h as libraries into bitr executable
bitr: tools/bitr.c tools/btor2.h selfie.h
	$(CC) $(CFLAGS) --include selfie.h --include tools/btor2.h $< -o $@

# Check bitr's simulator against mipster and riscr: every symbolic example,
# compiled to RISC-U and translated to RISC-R with a 1MB history stack, reads tests/bitr-input.txt and must
# stop in rotor's model of it with the emulator's exit code after the emulator's number of instructions, or,
# if the emulator throws an exception, with a bad state after that number of instructions
sim: bitr selfie riscr rotor
	for f in $(wildcard examples/symbolic/*.c); do \
	  b=$${f%.c}; \
	  ./selfie -c $$f -o $$b.m > /dev/null && \
	  ./riscr -l $$b.m -history 1 -t $$b.r > /dev/null || exit 1; \
	  for x in m r; do \
	    if [ $$x = m ]; then run="./selfie -l $$b.m -m 1"; model=$$b-rotorized.btor2; \
	    else run="./riscr -l $$b.r -m 1"; model=$$b-rotorized-riscr.btor2; fi; \
	    out=$$($$run < tests/bitr-input.txt 2>&1); \
	    e=$$(echo "$$out" | LC_ALL=C sed -n 's/.*with exit code \([0-9]*\).*/\1/p'); \
	    n=$$(echo "$$out" | LC_ALL=C sed -n 's/.*summary: \([0-9]*\) executed instructions.*/\1/p'); \
	    ./rotor -l $$b.$$x - $$e -heapallowance 2097152 -stackallowance 65536 > /dev/null || exit 1; \
	    if [ $$e -lt 11 ]; then expected="bad core-0-bad-exit-code after $$n instructions"; \
	    else expected="after $$((n + 1)) instructions"; fi; \
	    ./bitr $$model -l $$b.$$x -i tests/bitr-input.txt | grep -q "$$expected" || \
	      { echo "$$model: bitr disagrees with emulator, expected $$expected"; exit 1; }; \
	    echo "$$model: exit code $$e after $$n instructions as in emulator"; \
	  done; \
	done

# A loop without history, the bit-length loop: the loop with compound assignments and from, and the loop as
# C* has it, each read a byte with 8 bits and with 1 bit, exit as compiled by gcc, for which from(e) is
# nothing, and run back; the first leaves the history pointer where it is whatever the number of iterations,
# the second does not; riscr on mipster translates the first to the same binary
bit-length: selfie riscr selfie-riscr.h
	printf '\265' > tests/riscr-bitlength-8.txt
	printf '\1' > tests/riscr-bitlength-1.txt
	for t in tests/riscr-bitlength-test tests/riscr-bitlength-history-test; do \
	  $(CC) -w -D'uint64_t=unsigned long' -D'from(e)=' $$t.c -o riscr-bitlength-test || exit 1; \
	  for i in 8 1; do \
	    ./riscr-bitlength-test < tests/riscr-bitlength-$$i.txt; e=$$?; \
	    ./riscr -c $$t.c -history 1 -t $$t.r -rev 1 < tests/riscr-bitlength-$$i.txt > riscr-bitlength-test.txt; \
	    [ $$e = $$i ] && grep -q "with exit code $$e$$" riscr-bitlength-test.txt && \
	    grep -q "initial state restored bit for bit" riscr-bitlength-test.txt || \
	      { echo "$$t: wrong exit code or not reversed for $$i bits"; exit 1; }; \
	    eval h$$i=$$(sed -n 's/.*the history pointer of translated code, is \(.*\)/\1/p' riscr-bitlength-test.txt); \
	  done; \
	  echo "$$t: history pointer at $$h8 after 8 iterations and at $$h1 after 1"; \
	  if [ $$t = tests/riscr-bitlength-test ]; then [ "$$h8" = "$$h1" ] || exit 1; else [ "$$h8" != "$$h1" ] || exit 1; fi; \
	done
	./riscr -c tests/riscr-bitlength-test.c -history 1 -t tests/riscr-bitlength-test.r | grep "loop without history"
	./selfie -c selfie-riscr.h tools/riscr.c -m 64 -c tests/riscr-bitlength-test.c -history 1 -t tests/riscr-bitlength-file.r > /dev/null
	cmp tests/riscr-bitlength-test.r tests/riscr-bitlength-file.r
	echo "$@: the loop leaves no history, whatever the number of iterations"

# Check bitr's bounded model checker: in rotor's model of every symbolic example,
# compiled to RISC-U and translated to RISC-R, bitr finds an input that leads to a non-zero exit code, a division
# by zero, or an invalid memory access, and the emulator, run on that input, does the same after the same number
# of instructions, also where paths wait and are joined; on one example bitr then enumerates all such inputs and
# proves that all others halt; what a program prints may be any bytes, which the sed of macOS only reads with LC_ALL=C
bmc: bitr selfie riscr rotor
	for f in $(wildcard examples/symbolic/*.c); do \
	  b=$${f%.c}; \
	  ./selfie -c $$f -o $$b.m > /dev/null && \
	  ./riscr -l $$b.m -history 1 -t $$b.r > /dev/null || exit 1; \
	  for x in m r; do \
	    if [ $$x = m ]; then run="./selfie -l $$b.m -m 1"; model=$$b-rotorized-riscuonly.btor2; isa=-riscuonly; \
	    else run="./riscr -l $$b.r -m 1"; model=$$b-rotorized-riscr.btor2; isa=; fi; \
	    ./rotor -l $$b.$$x - 0 -Pnobadexitcode -Pgoodexitcode -heapallowance 2097152 -stackallowance 65536 $$isa > /dev/null || exit 1; \
	    for w in "-no wait" "-O wait" "-O carry"; do \
	    bad=$$(./bitr $$model -l $$b.$$x -bmc 5000 $$w -w $$b.witness | sed -n 's/.*: bad core-0-\([a-z-]*\) after \([0-9]*\) instructions/\1 \2/p' | head -1); \
	    [ -n "$$bad" ] || { echo "$$model: no bad state found"; exit 1; }; \
	    out=$$($$run < $$b.witness 2>&1); \
	    e=$$(echo "$$out" | LC_ALL=C sed -n 's/.*with exit code \([0-9]*\).*/\1/p'); \
	    n=$$(echo "$$out" | LC_ALL=C sed -n 's/.*summary: \([0-9]*\) executed instructions.*/\1/p'); \
	    case "$$bad" in \
	      good-exit-code*) [ $$e -gt 0 ] && [ $$e -lt 11 ] && [ "$${bad#* }" = $$n ] ;; \
	      division-by-zero*) [ $$e = 22 ] && [ "$${bad#* }" = $$n ] ;; \
	      *) [ $$e = 27 ] && [ "$${bad#* }" = $$((n + 1)) ] ;; \
	    esac || { echo "$$model ($$w): witness does not replay: bitr found $$bad, emulator exits with $$e after $$n instructions"; exit 1; }; \
	    echo "$$model: $$bad instructions, replayed in emulator with exit code $$e ($$w)"; \
	    done; \
	  done; \
	done
	./bitr examples/symbolic/division-by-zero-3-35-rotorized-riscuonly.btor2 -l examples/symbolic/division-by-zero-3-35.m -bmc 5000 -all | tee division-by-zero.bmc
	[ $$(grep -c "bad core-0-division-by-zero" division-by-zero.bmc) = 2 ]
	[ $$(grep -c "bad core-0-good-exit-code" division-by-zero.bmc) = 1 ]
	grep -q "halted after 107 instructions on all inputs that reach no bad state" division-by-zero.bmc

# The loop and babysat agree: on the instances in examples/sat and on every CNF with
# at most 100 variables that bitr generates when model checking the symbolic examples, which is as far as
# babysat's enumeration reaches
cdcl: bitr babysat selfie rotor
	rm -f examples/symbolic/*.cnf
	for f in $(wildcard examples/symbolic/*.c); do \
	  b=$${f%.c}; \
	  out=$$(./selfie -c $$f -o $$b.m 2>&1 && \
	    ./rotor -l $$b.m - 0 -Pnobadexitcode -Pgoodexitcode -riscuonly 2>&1 && \
	    ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 300 -all -dimacs $$b 100 2>&1) || \
	    { echo "$$out" | tail -n 20; echo "$$b: no CNF files"; exit 1; }; \
	done
	n=0; for f in examples/sat/*.cnf examples/symbolic/*.cnf; do \
	  a=$$(./babysat $$f | grep -o "is [un]*satisfiable"); \
	  c=$$(./bitr -sat $$f | grep -o "is [un]*satisfiable"); \
	  [ -n "$$a" ] && [ "$$a" = "$$c" ] || { echo "$$f: babysat says it $$a, the loop says it $$c"; exit 1; }; \
	  n=$$((n + 1)); \
	done; echo "$@: babysat and the loop agree on $$n instances"

# Inverse after forward is the identity: proven symbolically by bitr for one step
# of the RISC-R machine model from every state that satisfies the model's constraints, and forward after inverse
# as well; more steps follow by induction, each step of a run that reaches no bad state satisfies the constraints
identity: bitr rotor
	./rotor - 0 -riscr > /dev/null
	./rotor - 0 -riscr -inverse > /dev/null
	./bitr 64-bit-riscr-machine.btor2 -identity 64-bit-riscr-machine-inverse.btor2 | tee riscr-identity.txt
	grep -q "64-bit-riscr-machine-inverse.btor2 after 64-bit-riscr-machine.btor2 is the identity on all 20 states" riscr-identity.txt
	./bitr 64-bit-riscr-machine-inverse.btor2 -identity 64-bit-riscr-machine.btor2 | tee riscr-identity.txt
	grep -q "64-bit-riscr-machine.btor2 after 64-bit-riscr-machine-inverse.btor2 is the identity on all 20 states" riscr-identity.txt
	@echo "$@: the inverse RISC-R machine model undoes the forward model and the forward model the inverse, on all states"

# Prevent make from deleting intermediate target bitr
.SECONDARY: bitr

# Bennett mode: selfie translated to RISC-R compiles selfie on riscr
# to an identical binary and runs back to its initial state; riscr's translator reaches a fixed point
# on itself; takes about 3GB of memory for the history stack and a few minutes
bennett: riscr selfie selfie.h selfie-riscr.h
	./selfie -c selfie.c -o selfie-u.m
	./riscr -l selfie-u.m -t selfie-r.r -rev 4096 -c selfie.c -o selfie-r.m
	cmp selfie-u.m selfie-r.m
	./selfie -c selfie-riscr.h tools/riscr.c -o riscr-u.m
	./riscr -l riscr-u.m -t riscr-r.r
	./riscr -l riscr-r.r -m 3072 -l riscr-u.m -t riscr-r2.r
	cmp riscr-r.r riscr-r2.r
	@echo "$@: self-compilation reproduced in Bennett mode and reversed, translator at its fixed point"

# trusting-trust: Ken Thompson's compiler trojan and Wheeler's diverse
# double-compiling as a self-checking lesson, see examples/trusting-trust/README.md
trust: selfie selfie.h
# an honest identity compiler reproduces its own source byte for byte
	./selfie -c selfie.h examples/trusting-trust/stamp.c -m 16 examples/trusting-trust/stamp.c examples/trusting-trust/honest-stamp.c
	diff -q examples/trusting-trust/stamp.c examples/trusting-trust/honest-stamp.c
# the victim's own source exits 0 under an honest compiler
	./selfie -c selfie.h examples/trusting-trust/stamp.c -m 16 examples/trusting-trust/victim.c examples/trusting-trust/honest-victim.c
	./selfie -c selfie.h examples/trusting-trust/honest-victim.c -m 1 ; test $$? -eq 0
# the trojaned compiler injects exit code 42, found nowhere in victim.c
	./selfie -c selfie.h examples/trusting-trust/stamp-trojan.c -m 16 examples/trusting-trust/victim.c examples/trusting-trust/trojaned-victim.c
	./selfie -c selfie.h examples/trusting-trust/trojaned-victim.c -m 1 ; test $$? -eq 42
# diverse double-compiling: the suspect's output for clean stamp.c differs from the honest compiler's
	./selfie -c selfie.h examples/trusting-trust/stamp-trojan.c -m 16 examples/trusting-trust/stamp.c examples/trusting-trust/suspect-stamp.c
	! diff -q examples/trusting-trust/honest-stamp.c examples/trusting-trust/suspect-stamp.c
	@echo "$@: trojan detected by diverse double-compiling"
	rm -f examples/trusting-trust/honest-stamp.c examples/trusting-trust/honest-victim.c examples/trusting-trust/trojaned-victim.c examples/trusting-trust/suspect-stamp.c

bitr.h: tools/bitr.c
	sed 's/main(/bitr_main(/' tools/bitr.c > bitr.h

# Compile bitr-trace.c, the checker of the traces of bitr's loop, with bitr.h as library
bitr-trace: tests/bitr-trace.c bitr.h tools/btor2.h selfie.h
	$(CC) $(CFLAGS) --include selfie.h --include tools/btor2.h --include bitr.h $< -o $@

# The loop as bitr's solver: every formula that bitr generates when it model checks three of the symbolic
# examples, the slowest among them, of up to 91,000 variables, is solved again by the loop from its file,
# and the checker of traces replays the run to the answer
solver: bitr bitr-trace selfie rotor
	mkdir -p bitr-formulas
	for b in nested-recursion-fail-1-35 three-level-nested-loop-fail-1-35 division-by-zero-3-35; do \
	  ./selfie -c examples/symbolic/$$b.c -o examples/symbolic/$$b.m > /dev/null && \
	  ./rotor -l examples/symbolic/$$b.m - 0 $(model-options) -riscuonly > /dev/null || exit 1; \
	  ./bitr examples/symbolic/$$b-rotorized-riscuonly.btor2 -l examples/symbolic/$$b.m -bmc 5000 -dimacs bitr-formulas/$$b 1000000 > /dev/null; \
	done
	n=0; for f in bitr-formulas/*.cnf; do \
	  a=$$(./bitr -sat $$f -trace bitr.trace | grep -o "is [un]*satisfiable"); \
	  [ -n "$$a" ] || { echo "$$f: no answer"; exit 1; }; \
	  c=$$(./bitr-trace $$f bitr.trace | sed -n 's/.* replays to count \(.*\) worlds, with .*/\1/p'); \
	  case "$$c" in "") r="does not replay" ;; "0 of "*) r="is unsatisfiable" ;; *) r="is satisfiable" ;; esac; \
	  [ "$$a" = "$$r" ] || { echo "$$f: the loop says it $$a, its trace that it $$r"; exit 1; }; \
	  n=$$((n + 1)); \
	done; echo "$@: the loop answers $$n formulas of model checking, and every answer replays"


# what a count is over: one byte of input, for rotor's RISC-U and RISC-R models,
# and the rest of the open states, which are zero, with one byte on the input tape
over-riscu := -over input-buffer 0 8 -zero input-buffer
over-riscr := -over input-tapes 0 8 -zero input-tapes -fix tape-ends 0 1 -zero tape-ends -zero tape-opens -zero input-buffer

model-options := -Pnobadexitcode -Pgoodexitcode -heapallowance 2097152 -stackallowance 65536

# the families of examples/entropy at sizes that only the model checker counts, by paths: family, size, count
counted := branch-4-268435456 branch-8-72057594037927936 sum-8-120 sum-16-816 password-8-1

# the families of examples/entropy at the sizes that are checked: family, size, count
families := sum-1-1 sum-2-4 password-1-1 password-2-1 loop-1-1 loop-4-1 branch-1-128 branch-2-16384 factor-1-2

# The reference refuses a model with an open state that is not declared, counts
# what bitr enumerates on the symbolic examples, the same as RISC-U and as RISC-R,
# counts what the families of examples/entropy are built to have, also where a
# program reads twice, a byte each, a word of the tape per read, and runs on mipster;
# and the model checker counts what the reference counts, by paths and regions
# instead of by worlds, and what the families are built to have at sizes of up to
# 128 open bits, as RISC-U and as RISC-R, with and without joining paths and with paths
# that wait; with wait it also counts the same within a bound that paths reach;
# on the symbolic examples and on branch the model checker keeps the ledger of paths, and has
# no count if the worlds that are bad, halted, constrained, and open are not all worlds
count: bitr selfie riscr rotor
	b=examples/symbolic/division-by-zero-3-35; \
	./selfie -c $$b.c -o $$b.m > /dev/null && \
	./rotor -l $$b.m - 0 $(model-options) -riscuonly > /dev/null || exit 1; \
	./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -k 5000 -over input-buffer 0 8 | grep "state input-buffer .* is open" || \
	  { echo "$@: an open state that is not declared is not refused"; exit 1; }
	for f in $(wildcard examples/symbolic/*.c); do \
	  b=$${f%.c}; \
	  ./selfie -c $$f -o $$b.m > /dev/null && \
	  ./riscr -l $$b.m -history 1 -t $$b.r > /dev/null && \
	  ./rotor -l $$b.m - 0 $(model-options) -riscuonly > /dev/null && \
	  ./rotor -l $$b.r - 0 $(model-options) > /dev/null || exit 1; \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -k 5000 $(over-riscu) -v > $$b.count || exit 1; \
	  u=$$(sed -n 's/.*: count \(.*\) of 256 worlds.*/\1/p' $$b.count); \
	  r=$$(./bitr $$b-rotorized-riscr.btor2 -l $$b.r -k 5000 $(over-riscr) | sed -n 's/.*: count \(.*\) of 256 worlds.*/\1/p'); \
	  [ -n "$$u" ] && [ -n "$$r" ] || { echo "$$b: no count"; exit 1; }; \
	  sed -n 's/.*: world [0-9]*: bad \(.*\) after \([0-9]*\) instructions/\1 \2/p' $$b.count | sort -u > $$b.worlds; \
	  for k in 150 300; do \
	    ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc $$k -ledger $(over-riscu) | grep ": count " > bitr-count.txt; \
	    ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc $$k -ledger $(over-riscu) -O wait | grep ": count " | cmp -s - bitr-count.txt || \
	      { echo "$$b: with wait the model checker does not count the same as RISC-U within $$k instructions"; exit 1; }; \
	    ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc $$((4 * k)) -ledger $(over-riscr) | grep ": count " > bitr-count.txt; \
	    ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc $$((4 * k)) -ledger $(over-riscr) -O wait | grep ": count " | cmp -s - bitr-count.txt || \
	      { echo "$$b: with wait the model checker does not count the same as RISC-R within $$((4 * k)) instructions"; exit 1; }; \
	  done; \
	  case "$$u$$r" in \
	    *to*) \
	      ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000 | sed -n 's/.*: bad \(.*\) after \([0-9]*\) instructions/\1 \2/p' | head -1 > $$b.bitr; \
	      grep -qxF "$$(cat $$b.bitr)" $$b.worlds || { echo "$$b: the bad state bitr finds is in no world"; exit 1; }; \
	      echo "$$b: count $$u as RISC-U and $$r as RISC-R of 256 worlds, open at 5000 instructions, with the bad state bitr finds" ;; \
	    *) \
	      [ "$$u" = "$$r" ] || { echo "$$b: count $$u as RISC-U and $$r as RISC-R"; exit 1; }; \
	      cu=$$(./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5001 -ledger $(over-riscu) | sed -n 's/.*: count \(.*\) of 256 worlds.*/\1/p'); \
	      cr=$$(./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc 5001 -ledger $(over-riscr) | sed -n 's/.*: count \(.*\) of 256 worlds.*/\1/p'); \
	      [ "$$cu" = "$$u" ] && [ "$$cr" = "$$u" ] || { echo "$$b: the reference counts $$u, the model checker $$cu as RISC-U and $$cr as RISC-R"; exit 1; }; \
	      cu=$$(./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5001 -ledger $(over-riscu) -O wait | sed -n 's/.*: count \(.*\) of 256 worlds.*/\1/p'); \
	      cr=$$(./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc 5001 -ledger $(over-riscr) -O wait | sed -n 's/.*: count \(.*\) of 256 worlds.*/\1/p'); \
	      [ "$$cu" = "$$u" ] && [ "$$cr" = "$$u" ] || { echo "$$b: the reference counts $$u, the model checker with wait $$cu as RISC-U and $$cr as RISC-R"; exit 1; }; \
	      ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000 -all > $$b.bitr; \
	      sed -n 's/.*: bad \(.*\) after \([0-9]*\) instructions/\1 \2/p' $$b.bitr | sort -u | comm -13 - $$b.worlds | grep -q . && \
	        { echo "$$b: the reference reaches a bad state that bitr does not"; exit 1; }; \
	      if grep -q "witness input-buffer" $$b.bitr; then \
	        sed -n 's/.*: witness input-buffer\[0\] = \([0-9]*\)/\1/p' $$b.bitr | sort -n > $$b.inputs; \
	        sed -n 's/.*: world \([0-9]*\): bad .*/\1/p' $$b.count | sort -n | cmp -s - $$b.inputs || \
	          { echo "$$b: the inputs bitr enumerates are not the bad worlds of the reference"; exit 1; }; \
	      fi; \
	      echo "$$b: count $$u of 256 worlds as RISC-U and as RISC-R, the inputs bitr enumerates" ;; \
	  esac; \
	done
	for x in $(families); do \
	  f=$${x%%-*}; c=$${x##*-}; n=$${x#*-}; n=$${n%-*}; \
	  b=examples/entropy/$$f-$$n; \
	  sed "s/n = 1; \/\/ size/n = $$n; \/\/ size/" examples/entropy/$$f.c > $$b.c; \
	  case $$f in loop) bytes=1 ;; factor) bytes=$$((2 * n)) ;; *) bytes=$$n ;; esac; \
	  over=; i=0; while [ $$i -lt $$bytes ]; do over="$$over -over input-buffer $$i 8"; i=$$((i + 1)); done; \
	  ./selfie -c $$b.c -o $$b.m > /dev/null && \
	  ./rotor -l $$b.m - 0 -Pnobadexitcode -Pgoodexitcode -heapallowance 4096 -stackallowance 4096 -bytestoread $$bytes -riscuonly > /dev/null || exit 1; \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -k 20000 $$over -zero input-buffer | grep "count $$c of " || \
	    { echo "$$b: the count as RISC-U is not $$c"; exit 1; }; \
	  if [ $$bytes = 1 ]; then \
	    ./riscr -l $$b.m -history 1 -t $$b.r > /dev/null && \
	    ./rotor -l $$b.r - 0 $(model-options) > /dev/null || exit 1; \
	    ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -k 20000 $(over-riscr) | grep "count $$c of " || \
	      { echo "$$b: the count as RISC-R is not $$c"; exit 1; }; \
	  fi; \
	done
	for x in $(counted); do \
	  f=$${x%%-*}; c=$${x##*-}; n=$${x#*-}; n=$${n%-*}; \
	  b=examples/entropy/$$f-$$n; \
	  sed "s/n = 1; \/\/ size/n = $$n; \/\/ size/" examples/entropy/$$f.c > $$b.c; \
	  case $$f in factor) bytes=$$((2 * n)) ;; *) bytes=$$n ;; esac; \
	  case $$f in branch) led=-ledger ;; *) led=-count ;; esac; \
	  over=; tape=; i=0; while [ $$i -lt $$bytes ]; do over="$$over -over input-buffer $$i 8"; tape="$$tape -over input-tapes $$i 8"; i=$$((i + 1)); done; \
	  ./selfie -c $$b.c -o $$b.m > /dev/null && \
	  ./riscr -l $$b.m -history 1 -t $$b.r > /dev/null && \
	  ./rotor -l $$b.m - 0 $(model-options) -bytestoread $$bytes -riscuonly > /dev/null && \
	  ./rotor -l $$b.r - 0 $(model-options) > /dev/null || exit 1; \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 20000 $$led $$over -zero input-buffer | grep ": count $$c of " || \
	    { echo "$$b: the model checker does not count $$c as RISC-U"; exit 1; }; \
	  ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc 20000 $$led $$tape -zero input-tapes -fix tape-ends 0 $$((8 * bytes - 7)) -zero tape-ends -zero tape-opens -zero input-buffer | grep ": count $$c of " || \
	    { echo "$$b: the model checker does not count $$c as RISC-R"; exit 1; }; \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 20000 $$led $$over -zero input-buffer -no join | tee bitr-count.txt | grep -q ": count $$c of " || \
	    { echo "$$b: the model checker without join does not count $$c as RISC-U"; exit 1; }; \
	  ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc 20000 $$led $$tape -zero input-tapes -fix tape-ends 0 $$((8 * bytes - 7)) -zero tape-ends -zero tape-opens -zero input-buffer -no join | grep -q ": count $$c of " || \
	    { echo "$$b: the model checker without join does not count $$c as RISC-R"; exit 1; }; \
	  echo "$$b: the same count without join, with$$(sed -n 's/.*: \([0-9]* paths forked\).*/ \1/p' bitr-count.txt) as RISC-U"; \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 20000 $$led $$over -zero input-buffer -O wait | tee bitr-count.txt | grep -q ": count $$c of " || \
	    { echo "$$b: the model checker with wait does not count $$c as RISC-U"; exit 1; }; \
	  ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc 20000 $$led $$tape -zero input-tapes -fix tape-ends 0 $$((8 * bytes - 7)) -zero tape-ends -zero tape-opens -zero input-buffer -O wait | grep -q ": count $$c of " || \
	    { echo "$$b: the model checker with wait does not count $$c as RISC-R"; exit 1; }; \
	  echo "$$b: the same count with wait, with$$(sed -n 's/.*: \([0-9]* paths forked\).*/ \1/p' bitr-count.txt) as RISC-U"; \
	done
	for x in sum-2-0-0-4 factor-1-156-180-1; do \
	  c=$${x##*-}; b=examples/entropy/$${x%%-*}-$$(echo $$x | cut -d- -f2); first=$$(echo $$x | cut -d- -f3); second=$$(echo $$x | cut -d- -f4); \
	  ./riscr -l $$b.m -history 1 -t $$b.r > /dev/null && \
	  ./rotor -l $$b.m - 0 $(model-options) -bytestoread 2 -riscuonly > /dev/null && \
	  ./rotor -l $$b.r - 0 $(model-options) > /dev/null || exit 1; \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -k 20000 -zero input-buffer \
	    -fix input-buffer 0 $$first -over input-buffer 0 2 -fix input-buffer 1 $$second -over input-buffer 1 2 | grep "count $$c of 16 " || \
	    { echo "$$b: the count over two bits of two bytes as RISC-U is not $$c"; exit 1; }; \
	  ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -k 20000 -zero input-tapes -fix tape-ends 0 9 -zero tape-ends -zero tape-opens -zero input-buffer \
	    -fix input-tapes 0 $$first -over input-tapes 0 2 -fix input-tapes 1 $$second -over input-tapes 1 2 | grep "count $$c of 16 " || \
	    { echo "$$b: the count over two bits of two bytes as RISC-R is not $$c"; exit 1; }; \
	done
	b=examples/symbolic/division-by-zero-3-35; \
	./rotor -l $$b.m - 0 -Pnobadexitcode -Pgoodexitcode -heapallowance 4096 -stackallowance 4096 -riscuonly > /dev/null || exit 1; \
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 512 $$b-rotorized-riscuonly.btor2 -l $$b.m -k 5000 -fix input-buffer 0 48 -over input-buffer 0 2 -zero input-buffer | tee bitr-count.txt; \
	grep -q "count 3 of 4 worlds, entropy 1.58 of 2.00 bits" bitr-count.txt || { echo "$@: bitr on mipster does not count 3 of the inputs 48 to 51"; exit 1; }

# The loop on the formulas of examples/sat and on the formulas that model
# checking the symbolic examples generates, as make cdcl does. For every setting
# of the switches the ledger accounts for all worlds and the trace replays to the
# count, with every learned clause shown to follow; the counts are the reference's
# where it can enumerate; the answer to whether is bitr's, and babysat's up to 20
# variables, where with all switches off the first world found is babysat's too;
# the loop and the checker of traces run on mipster
ledger: bitr bitr-trace babysat selfie rotor
	for f in $(wildcard examples/symbolic/*.c); do \
	  b=$${f%.c}; \
	  out=$$(./selfie -c $$f -o $$b.m 2>&1 && \
	    ./rotor -l $$b.m - 0 -Pnobadexitcode -Pgoodexitcode -riscuonly 2>&1 && \
	    ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 300 -all -dimacs $$b 100 2>&1) || \
	    { echo "$$out" | tail -n 20; echo "$$b: no CNF files"; exit 1; }; \
	done
	n=0; for f in examples/sat/*.cnf examples/entropy/*.cnf examples/symbolic/*.cnf; do \
	  v=$$(sed -n 's/^p cnf \([0-9]*\) .*/\1/p' $$f); \
	  c=$$(./bitr -cnf $$f -count -trace bitr.trace | tee bitr-ledger.txt | sed -n 's/.*: count \(.*\) worlds, .*/\1/p'); \
	  [ -n "$$c" ] && grep -q "ledger: .* open: all " bitr-ledger.txt || { echo "$$f: no count, or a ledger that does not account for all worlds"; exit 1; }; \
	  ./bitr-trace $$f bitr.trace | grep -q "replays to count $$c worlds" || { echo "$$f: the trace does not replay to count $$c"; exit 1; }; \
	  if [ $$v -le 20 ]; then \
	    ./bitr -cnf $$f -reference | grep -q ": count $$c worlds" || { echo "$$f: the reference does not count $$c"; exit 1; }; \
	    ./bitr -cnf $$f -count -O0 -trace bitr.trace | tee bitr-ledger.txt | grep -q ": count $$c worlds" && grep -q "ledger: .* open: all " bitr-ledger.txt || \
	      { echo "$$f: with all switches off the count is not $$c, or the ledger does not account for all worlds"; exit 1; }; \
	    ./bitr-trace $$f bitr.trace | grep -q "replays to count $$c worlds" || { echo "$$f: the trace with all switches off does not replay to count $$c"; exit 1; }; \
	  fi; \
	  a=$$(./bitr -sat $$f | grep -o "is [un]*satisfiable"); \
	  if [ $$v -le 20 ]; then \
	    d=$$(./babysat $$f | grep -o "is [un]*satisfiable"); \
	    [ -n "$$a" ] && [ "$$a" = "$$d" ] || { echo "$$f: bitr says it $$a, babysat says it $$d"; exit 1; }; \
	  fi; \
	  for o in "-no learn" "-no watch" "-no reduce -no branch -no phase" "-limits 4 8" "-no propagate"; do \
	    if [ $$v -le 20 ] || [ "$$o" != "-no propagate" ]; then \
	      ./bitr -cnf $$f -count $$o -trace bitr.trace | tee bitr-ledger.txt | grep -q ": count $$c worlds" && grep -q "ledger: .* open: all " bitr-ledger.txt || \
	        { echo "$$f: with $$o the count is not $$c, or the ledger does not account for all worlds"; exit 1; }; \
	      ./bitr-trace $$f bitr.trace | grep -q "replays to count $$c worlds" || { echo "$$f: the trace with $$o does not replay to count $$c"; exit 1; }; \
	    fi; \
	  done; \
	  case "$$c" in "0 of"*) [ "$$a" = "is unsatisfiable" ] ;; *) [ "$$a" = "is satisfiable" ] ;; esac || \
	    { echo "$$f: the count is $$c, but bitr says it $$a"; exit 1; }; \
	  for o in "-first" "-first -limits 4 8" "-first -no jump" "-first -no watch" "-first -no jump -no watch" "-first -no restart" "-first -no branch" "-first -no phase" "-first -no reduce" "-first -O pure" "-first -O pure -no jump" "-first -no learn" "-first -no propagate" "-first -O0"; do \
	    if [ $$v -gt 20 ]; then case "$$o" in *propagate|*O0) continue ;; esac; fi; \
	    ./bitr -cnf $$f $$o -trace bitr.trace > bitr-ledger.txt; \
	    grep -q "ledger: .* open: a" bitr-ledger.txt && [ "$$(grep -o 'is [un]*satisfiable' bitr-ledger.txt)" = "$$a" ] || \
	      { echo "$$f: with $$o the answer is not that it $$a, or the ledger does not account for all worlds"; exit 1; }; \
	    ./bitr-trace $$f bitr.trace | grep -q "replays to count" || { echo "$$f: the trace with $$o does not replay"; exit 1; }; \
	  done; \
	  if [ "$$a" = "is satisfiable" ] && [ $$v -le 20 ]; then \
	    [ "$$(sed -n 's/.* is satisfiable with //p' bitr-ledger.txt)" = "$$(./babysat $$f | sed -n 's/.* is satisfiable with //p')" ] || \
	      { echo "$$f: with all switches off the first world found is not babysat's"; exit 1; }; \
	  fi; \
	  n=$$((n + 1)); \
	done; echo "$@: counts, ledgers, traces, and answers agree on $$n formulas"
	./bitr -cnf examples/sat/pigeonhole-4-3.cnf -count -O0 | grep "regions undecided"
	./bitr -cnf examples/sat/pigeonhole-4-3.cnf -count | grep "regions undecided"
	./bitr -cnf examples/entropy/pigeonhole-7-6.cnf -count -no learn | grep "regions undecided"
	./bitr -cnf examples/entropy/pigeonhole-7-6.cnf -count -no reduce -no branch -no phase | grep "regions undecided"
	./bitr -cnf examples/entropy/pigeonhole-7-6.cnf -count | grep "regions undecided"
	./bitr -cnf examples/entropy/pigeonhole-7-6.cnf -count -no watch | grep "clauses visited"
	./bitr -cnf examples/entropy/pigeonhole-7-6.cnf -first -limits 4 8 -trace bitr.trace | grep "[1-9][0-9]* forgotten, [1-9][0-9]* restarts" || { echo "$@: no restart, or no clause forgotten"; exit 1; }
	./bitr-trace examples/entropy/pigeonhole-7-6.cnf bitr.trace | grep "replays to count 0 of .* after [1-9][0-9]* restarts and [1-9][0-9]* jumps" || { echo "$@: the trace with restarts does not replay"; exit 1; }
	./bitr -cnf examples/entropy/pigeonhole-7-6.cnf -first -trace bitr.trace > /dev/null && \
	./bitr-trace examples/entropy/pigeonhole-7-6.cnf bitr.trace | grep "[1-9][0-9]* of the learned clauses follow from the clauses named" || { echo "$@: no learned clause is checked by the clauses it names"; exit 1; }
	awk '/^h / && !done { print "h 1 0"; done = 1; next } { print }' bitr.trace > bitr-wrong.trace; \
	./bitr-trace examples/entropy/pigeonhole-7-6.cnf bitr-wrong.trace | grep "learned clause does not follow from the clauses named\|a clause named implies nothing" || { echo "$@: a learned clause is accepted by clauses it does not follow from"; exit 1; }
	./bitr -cnf examples/sat/rivest.cnf -count -trace bitr.trace > /dev/null && { echo "l 1 0"; cat bitr.trace; } > bitr-wrong.trace; \
	./bitr-trace examples/sat/rivest.cnf bitr-wrong.trace | grep "learned clause does not follow" || { echo "$@: a clause that does not follow is accepted as learned"; exit 1; }
	./bitr -cnf examples/sat/rivest.cnf -count -trace bitr.trace > /dev/null && sed 's/^e \([0-9]*\)$$/e 1/' bitr.trace > bitr-wrong.trace; \
	./bitr-trace examples/sat/rivest.cnf bitr-wrong.trace | grep "region is not empty by the clause" || { echo "$@: a wrong trace replays"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 64 -cnf examples/sat/pigeonhole-4-3.cnf -count -trace bitr.trace | tee bitr-ledger.txt; \
	grep -q "count 0 of 4096 worlds" bitr-ledger.txt && grep -q "ledger: .* open: all 4096 worlds" bitr-ledger.txt || { echo "$@: bitr on mipster does not count 0 of 4096"; exit 1; }
	./selfie -c selfie.h tools/btor2.h bitr.h tests/bitr-trace.c -m 64 examples/sat/pigeonhole-4-3.cnf bitr.trace | tee bitr-ledger.txt; \
	grep -q "replays to count 0 of 4096 worlds" bitr-ledger.txt || { echo "$@: the checker of traces on mipster does not replay to 0 of 4096"; exit 1; }

# The running example of bitr.md, tests/bitr-example.btor2, 2 of 256 worlds: the reference counts them; bitr
# counts them as the baseline does, by unrolling, blasting, and a truth table, then without blasting what is
# known, then without unrolling what is not reached, then without looking at every world, with the numbers
# that bitr.md has; it lists the two; the baseline runs on mipster; and on rotor's model of a binary, bitr
# without fork finds a bad state that is reached before the program counter depends on the input
example-eager := -no fork -no loop -no fold -no hash -no cancel

example: bitr selfie rotor
	./bitr tests/bitr-example.btor2 -k 10 -over x 0 8 | grep ": count 2 of 256 worlds" || { echo "$@: the reference does not count 2"; exit 1; }
	check() { \
	  ./bitr tests/bitr-example.btor2 -bmc 4 -ledger -over x 0 8 $$4 > bitr-example.txt; \
	  grep -q ": count 2 \(to 256 \)\?of 256 worlds" bitr-example.txt || { echo "$@: with $$4 bitr does not count 2"; exit 1; }; \
	  grep -q ": $$1 and-nodes" bitr-example.txt && grep -q ": $$2 SAT calls" bitr-example.txt && grep -q "$$3" bitr-example.txt || \
	    { echo "$@: with $$4 bitr does not take $$1 and-nodes, $$2 questions, $$3, as bitr.md says"; exit 1; }; \
	  echo "$@: count 2 of 256 with $$1 and-nodes, $$2 questions, $$3 ($${4:-all switches as they are})"; \
	}; \
	check 851 7 "1027 rows" "$(example-eager)" && \
	check 73 3 "513 rows" "-no fork -no loop" && \
	check 42 8 "1157 rows" "-no loop" && \
	check 42 8 "146 decisions" "-no choice" && \
	check 42 8 "291 regions, 16493 work, 533 kept" "-no choice" && \
	check 42 8 "146 decisions" "" && \
	check 42 8 "291 regions, 11235 work, 435 kept" ""
	cp tests/bitr-example.btor2 bitr-example-lemma.btor2; \
	printf '90 not 1 51\n91 or 1 90 60\n92 constraint 91 at-1-x-is-at-least-128\n' >> bitr-example-lemma.btor2; \
	./bitr bitr-example-lemma.btor2 -bmc 4 -ledger -over x 0 8 | grep "ledger of paths: 2 bad, 254 halted, 0 constrained, 0 open: all 256 worlds" || \
	  { echo "$@: a lemma that is true takes worlds out"; exit 1; }
	./bitr bitr-example-lemma.btor2 -bmc 4 -count -lemmas -over x 0 8 | grep "1 of 1 lemmas hold in all worlds for 4 instructions" || \
	  { echo "$@: a lemma that is true is not said to hold"; exit 1; }
	cp tests/bitr-example.btor2 bitr-example-lemma.btor2; \
	printf '90 not 1 53\n91 ugte 1 31 30\n92 or 1 90 91\n93 constraint 92 at-3-s-is-at-least-x\n' >> bitr-example-lemma.btor2; \
	./bitr bitr-example-lemma.btor2 -bmc 4 -ledger -over x 0 8 | grep "ledger of paths: 1 bad, 127 halted, 128 constrained, 0 open: all 256 worlds" || \
	  { echo "$@: the ledger of paths does not show the 128 worlds that a wrong lemma takes out"; exit 1; }; \
	./bitr bitr-example-lemma.btor2 -k 10 -over x 0 8 | grep ": count 1 of 128 worlds" || \
	  { echo "$@: the reference does not count 1 of the 128 worlds that a wrong lemma leaves"; exit 1; }
	./bitr bitr-example-lemma.btor2 -bmc 4 -count -lemmas -over x 0 8 > bitr-example.txt; \
	grep -q "lemma at-3-s-is-at-least-x violated after 3 instructions" bitr-example.txt && grep -q "0 of 1 lemmas hold in all worlds" bitr-example.txt || \
	  { echo "$@: a lemma that is wrong is not said to be violated"; exit 1; }; \
	x=$$(sed -n 's/.*: lemma world x = \([0-9]*\)$$/\1/p' bitr-example.txt); \
	[ -n "$$x" ] && [ "$$x" -ge 128 ] || { echo "$@: the world $$x does not violate the lemma"; exit 1; }; \
	echo "$@: the lemma that is wrong is violated by x = $$x"
	./bitr tests/bitr-example.btor2 -bmc 4 -all | grep "witness x = " | sort | tr '\n' ' ' | grep "witness x = 167 .*witness x = 77 " || { echo "$@: bitr does not list 77 and 167"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 64 tests/bitr-example.btor2 -bmc 4 -count -over x 0 8 $(example-eager) | tee bitr-example.txt; \
	grep -q ": count 2 to 256 of 256 worlds" bitr-example.txt || { echo "$@: the baseline on mipster does not count 2"; exit 1; }
	b=examples/symbolic/division-by-zero-3-35; \
	./selfie -c $$b.c -o $$b.m > /dev/null && \
	./rotor -l $$b.m - 0 $(model-options) -riscuonly > /dev/null || exit 1; \
	./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000 -no fork | grep ": bad core-0-division-by-zero after 77 instructions" || \
	  { echo "$@: without fork bitr does not find the division by zero"; exit 1; }

# The switches of the words: on two models of one operator each, a product and a sum of open bytes, bitr
# enumerates the same bad inputs with and without fold, hash, and cancel, as many as the reference counts;
# on a model of a binary it does without hash, and without fold if the loop is asked instead (ask);
# and bitr without fold runs on mipster, with and without ask. A state without next is an input, open again in
# every step: on tests/bitr-open.btor2 each of two bad states is reached after a step only because one is, with
# and without fork and prove, which must not prove that there is none; and it is not counted over
words: bitr selfie rotor
	for o in "" "-no fold"; do \
	  ./bitr tests/bitr-order.btor2 -bmc 1 $$o | grep "bad ordered after 1 instructions" || exit 1; \
	  ./bitr tests/bitr-wrap.btor2 -bmc 1 $$o | grep "bad sum-is-zero after 1 instructions" || exit 1; \
	  ./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 64 tests/bitr-order.btor2 -bmc 1 $$o | grep "bad ordered after 1 instructions" || exit 1; \
	  ./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 64 tests/bitr-wrap.btor2 -bmc 1 $$o | grep "bad sum-is-zero after 1 instructions" || exit 1; \
	done
	for b in "40 once-is-5" "41 last-is-3-and-often-is-4"; do \
	  grep -v "^$$(( 81 - $${b%% *} )) bad" tests/bitr-open.btor2 > bitr-words.btor2; \
	  for o in "" "-no fork" "-O prove" "-no fork -O prove" "-no loop"; do \
	    ./bitr bitr-words.btor2 -bmc 10 $$o | grep -q "bad $${b#* } after 2 instructions" || \
	      { echo "$@: with $$o bitr does not find $${b#* }, which a state without next reaches in the second step"; exit 1; }; \
	  done; \
	  echo "$@: $${b#* } is found, with a state that is open in every step"; \
	done
	./bitr tests/bitr-open.btor2 -bmc 10 -count -over often 0 8 | grep "has no next and is open in every step" || \
	  { echo "$@: bitr counts over a state that is open in every step"; exit 1; }
	(cat tests/bitr-steps.btor2; echo "50 state 2 u"; echo "51 init 2 50 13"; echo "52 eq 1 50 10"; echo "53 bad 52 u-is-0") > bitr-words.btor2; \
	./bitr bitr-words.btor2 -k 5 | grep "5 instructions executed, bound reached" || \
	  { echo "$@: the simulator does not run a model with a state without next"; exit 1; }
	for m in product sum btor2 choice wide; do \
	  f=tests/bitr-words-$$m.btor2; \
	  ./bitr $$f -bmc 4 -all | grep ": bad \|: witness " | sort > bitr-words.txt; \
	  w=$$(grep -c ": bad " bitr-words.txt); \
	  [ $$w -gt 0 ] || { echo "$$f: no bad input"; exit 1; }; \
	  for o in "-no fold" "-no hash" "-no fold -no hash" "-no cancel" "-no fold -no hash -no cancel" "-O ask" "-O ask -no fold" "-O ask -no fold -no hash" "-no choice" "-no choice -O ask" "-no fork" "-no fork -no choice"; do \
	    ./bitr $$f -bmc 4 -all $$o | grep ": bad \|: witness " | sort | cmp -s - bitr-words.txt || \
	      { echo "$$f: with $$o bitr does not find the same bad inputs"; exit 1; }; \
	  done; \
	  if [ $$m = product ]; then over="-over x 0 8 -over y 0 8"; elif [ $$m = choice ]; then over="-over x 0 4"; else over="-over x 0 8"; fi; \
	  ./bitr $$f -k 4 $$over | grep -q ": count $$w \(to [0-9]* \)\?of " || { echo "$$f: the reference does not count $$w"; exit 1; }; \
	  echo "$$f: $$w bad inputs with and without fold, hash, cancel, ask, and choice, as the reference counts"; \
	done
	./bitr tests/bitr-words-sum.btor2 -bmc 4 -all | grep "and-nodes"
	./bitr tests/bitr-words-sum.btor2 -bmc 4 -all -no fold -no hash | grep "and-nodes"
	b=examples/symbolic/division-by-zero-3-35; \
	./selfie -c $$b.c -o $$b.m > /dev/null && \
	./rotor -l $$b.m - 0 $(model-options) -riscuonly > /dev/null || exit 1; \
	./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000 -all | grep ": bad \|: witness " > bitr-words.txt; \
	./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000 -all -no hash | grep ": bad \|: witness " | cmp -s - bitr-words.txt || \
	  { echo "$$b: without hash bitr does not find the same bad inputs"; exit 1; }; \
	for o in "-O ask" "-O ask -no fold"; do \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000 -all $$o | tee bitr-ask.txt | grep ": bad \|: witness " | cmp -s - bitr-words.txt || \
	    { echo "$$b: with $$o bitr does not find the same bad inputs"; exit 1; }; \
	  echo "$$b: the same bad inputs with $$o:$$(sed -n 's/.*: \(.* words asked, .* are constants\)/ \1/p' bitr-ask.txt)"; \
	done
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 64 tests/bitr-words-sum.btor2 -bmc 4 -all -no fold | tee bitr-words.txt; \
	[ $$(grep -c "bad sum-is-77" bitr-words.txt) = 2 ] || { echo "$@: bitr without fold on mipster does not find the 2 bad inputs"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 64 tests/bitr-words-sum.btor2 -bmc 4 -all -no fold -O ask | tee bitr-words.txt; \
	[ $$(grep -c "bad sum-is-77" bitr-words.txt) = 2 ] || { echo "$@: bitr with ask and without fold on mipster does not find the 2 bad inputs"; exit 1; }
	./bitr tests/bitr-words-wide.btor2 -bmc 4 -all | grep "bad \|witness \|measure" | sed 's/^[^:]*: //' > bitr-words.txt; \
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 256 tests/bitr-words-wide.btor2 -bmc 4 -all | grep "bad \|witness \|measure" | sed 's/^[^:]*: //' | cmp - bitr-words.txt || \
	  { echo "$@: bitr on mipster does not say the same of words of more than 64 bits"; exit 1; }; \
	cat bitr-words.txt

# The yardstick, not a check: what bitr costs on a fixed set of formulas and models, by default and with each
# switch turned around, one at a time, as a table of seconds; "-" is no answer in $(yardstick-seconds) seconds,
# and "WRONG" an answer that is not the answer by default, which no switch may give. The questions are whether
# and how many on a formula, the first bad state on a model of a symbolic example, and the count on a model of
# a family of examples/entropy. The last two rows are the instances answered per column and the seconds over the
# instances that all columns answer.
# a part of the table: make yardstick yardstick-models="branch-8 factor-2" yardstick-formulas= yardstick-table=part.txt
yardstick-formulas := $(wildcard examples/sat/*.cnf) $(sort $(wildcard examples/entropy/*.cnf)) $(sort $(wildcard examples/yardstick/*.cnf))
yardstick-models   := $(wildcard examples/symbolic/*.c) branch-8 branch-12 sum-8 sum-16 password-8 loop-64 factor-2
yardstick-switches := -no+propagate -no+learn -no+reduce -no+watch -no+jump -no+branch -no+phase -no+restart -O+pure -no+hash -no+cancel -O+ask -no+choice -no+join -O+wait -O+carry
yardstick-seconds  := 20
yardstick-table    := yardstick.txt

yardstick: bitr selfie riscr rotor
	echo "instance | question | default$$(for s in $(yardstick-switches); do printf ' | %s' "$$(echo $$s | tr + ' ')"; done)" > $(yardstick-table)
	row() { \
	  name=$$1; question=$$2; shift 2; \
	  line="$$name | $$question"; expected=; \
	  for s in default $(yardstick-switches); do \
	    if [ $$s = default ]; then o=; else o=$$(echo $$s | tr + ' '); fi; \
	    t=$$(date +%s%N); \
	    if timeout $(yardstick-seconds) "$$@" $$o > yardstick.out 2>&1; then \
	      cell=$$(echo $$(( ($$(date +%s%N) - t) / 10000000 )) | awk '{ printf "%.2f", $$1 / 100 }'); \
	      case $$question in \
	        first) answer=$$(grep -c ": bad " yardstick.out | sed 's/^[1-9][0-9]*$$/bad/') ;; \
	        whether) answer=$$(grep -o "is [un]*satisfiable" yardstick.out | head -1) ;; \
	        *) answer=$$(grep ": count " yardstick.out | head -1 | sed 's/^[^:]*: //') ;; \
	      esac; \
	      if [ $$s = default ]; then expected=$$answer; fi; \
	      if [ -n "$$expected" ] && [ "$$answer" != "$$expected" ]; then cell=WRONG; fi; \
	    else cell=-; fi; \
	    line="$$line | $$cell"; \
	  done; \
	  echo "$$line" | tee -a $(yardstick-table); \
	}; \
	for f in $(yardstick-formulas); do \
	  row $$(basename $$f) whether ./bitr -sat $$f; \
	  row $$(basename $$f) many ./bitr -cnf $$f -count; \
	done; \
	for f in $(yardstick-models); do \
	  case $$f in \
	    *.c) b=$${f%.c}; bytes=1; question=first ;; \
	    *) n=$${f#*-}; b=examples/entropy/$$f; question=count; \
	       sed "s/n = 1; \/\/ size/n = $$n; \/\/ size/" examples/entropy/$${f%-*}.c > $$b.c; \
	       case $$f in loop-*) bytes=1 ;; factor-*) bytes=$$((2 * n)) ;; *) bytes=$$n ;; esac ;; \
	  esac; \
	  ./selfie -c $$b.c -o $$b.m > /dev/null && \
	  ./riscr -l $$b.m -history 1 -t $$b.r > /dev/null && \
	  ./rotor -l $$b.m - 0 $(model-options) -bytestoread $$bytes -riscuonly > /dev/null && \
	  ./rotor -l $$b.r - 0 $(model-options) -bytestoread $$bytes > /dev/null || exit 1; \
	  u=; r=; i=0; while [ $$i -lt $$bytes ]; do u="$$u -over input-buffer $$i 8"; r="$$r -over input-tapes $$i 8"; i=$$((i + 1)); done; \
	  u="-count $$u -zero input-buffer"; \
	  r="-count $$r -zero input-tapes -fix tape-ends 0 $$((8 * bytes - 7)) -zero tape-ends -zero tape-opens -zero input-buffer"; \
	  if [ $$question = first ]; then u=; r=; fi; \
	  row "$$(basename $$b) RISC-U" $$question ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 200000 $$u; \
	  row "$$(basename $$b) RISC-R" $$question ./bitr $$b-rotorized-riscr.btor2 -l $$b.r -bmc 200000 $$r; \
	done
	awk -F ' [|] ' 'NR > 1 { all = 1; for (i = 3; i <= NF; i++) if ($$i !~ /^[0-9.]+$$/) all = 0; for (i = 3; i <= NF; i++) { if ($$i ~ /^[0-9.]+$$/) { answered[i]++; if (all) seconds[i] += $$i } if ($$i == "WRONG") wrong++ } columns = NF } \
	  END { line = "answered | of " NR - 1; for (i = 3; i <= columns; i++) line = line " | " answered[i] + 0; print line; \
	        line = "seconds | where all answer"; for (i = 3; i <= columns; i++) line = line " | " sprintf("%.2f", seconds[i]); print line; \
	        if (wrong > 0) { print "yardstick: " wrong " wrong answers"; exit 1 } }' $(yardstick-table) | tee -a $(yardstick-table)

# The goals of a run that stops at a bound: with -goals bitr prints each path at the bound with the
# number of its worlds, where it is, and one of its worlds. On the running example stopped after 2 steps
# these are the two halves of 128 worlds; on a symbolic example stopped after 300 instructions the goals
# are as many worlds as the ledger of paths has open, and each world printed is at the bound for the
# reference, which runs it, and a world that is in no goal is not.
goals: bitr selfie rotor
	./bitr tests/bitr-example.btor2 -bmc 2 -ledger -goals -over x 0 8 > bitr-goals.txt; \
	[ $$(grep -c ": goal [12]: 128 worlds at the bound of 2 instructions" bitr-goals.txt) = 2 ] && \
	grep -q "ledger of paths: 0 bad, 0 halted, 0 constrained, 256 open" bitr-goals.txt || \
	  { echo "$@: the running example after 2 steps is not two goals of 128 worlds"; exit 1; }
	b=examples/symbolic/three-level-nested-loop-fail-1-35; \
	./selfie -c $$b.c -o $$b.m > /dev/null && \
	./rotor -l $$b.m - 0 $(model-options) -riscuonly > /dev/null || exit 1; \
	./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 300 -ledger -goals -over input-buffer 0 8 -zero input-buffer > bitr-goals.txt; \
	worlds=$$(sed -n 's/.*: goal [0-9]*: \([0-9]*\) worlds at the bound.*/\1/p' bitr-goals.txt | awk '{ s += $$1 } END { print s }'); \
	open=$$(sed -n 's/.*ledger of paths: .* constrained, \([0-9]*\) open.*/\1/p' bitr-goals.txt); \
	[ -n "$$open" ] && [ "$$open" != 0 ] && [ "$$worlds" = "$$open" ] || \
	  { echo "$@: the goals have $$worlds worlds and the ledger of paths has $$open open"; exit 1; }; \
	for v in $$(sed -n 's/.*: goal world input-buffer\[0\] = \([0-9]*\)$$/\1/p' bitr-goals.txt); do \
	  ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -k 299 -fix input-buffer 0 $$v -zero input-buffer | grep -q "count 0 to 1 of 1 worlds" || \
	    { echo "$@: the world $$v of a goal is not at the bound for the reference"; exit 1; }; \
	done; \
	./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -k 299 -fix input-buffer 0 55 -zero input-buffer | grep -q "count 0 of 1 worlds" || \
	  { echo "$@: the world 55, which is in no goal, is at the bound for the reference"; exit 1; }; \
	echo "$@: $$(grep -c ': goal [0-9]*: ' bitr-goals.txt) goals of $$worlds worlds, as many as are open, and each world printed is at the bound for the reference"

# Induction over steps: tests/bitr-steps.btor2 is a counter that goes from 0 to 10 and starts again, and is bad
# at 13. With prove bitr says that no bad state is ever reached, after 3 good steps from any state, with a bound
# of 3 and not with one of 2; with the constraint that the counter is at most 12 after 1. A counter that starts
# at 11 reaches 13 after 2 steps: with a bound that is too small to see it bitr does not say that it is safe,
# and with one that is not it finds the bad state. Without prove no bound says so; and prove runs on mipster.
# On tests/bitr-hard.btor2, which says that multiplication distributes, the question from any state is too hard:
# it is given up, which is not a proof, and the bounded check goes on, to the bound or to a bad state.
prove: bitr selfie
	for o in "-bmc 20" "-bmc 3" "-bmc 20 -no fork" "-bmc 20 -no fork -no carry" "-bmc 20 -no loop" "-bmc 20 -no fold"; do \
	  ./bitr tests/bitr-steps.btor2 $$o -O prove | grep "from any state none after 3 good ones" || \
	    { echo "$@: with $$o bitr does not prove by induction over 3 steps that the counter is never 13"; exit 1; }; \
	done
	./bitr tests/bitr-steps.btor2 -bmc 2 -O prove > bitr-prove.txt; \
	grep -q "from any state" bitr-prove.txt && { echo "$@: bitr claims a proof with a bound that is too small for it"; exit 1; }; \
	grep "bound of 2 instructions reached" bitr-prove.txt
	./bitr tests/bitr-steps.btor2 -bmc 20 > bitr-prove.txt; \
	grep -q "from any state" bitr-prove.txt && { echo "$@: bitr proves without being asked to"; exit 1; }; \
	grep "bound of 20 instructions reached" bitr-prove.txt
	sed 's/^10 constd 2 0/10 constd 2 11/' tests/bitr-steps.btor2 > bitr-prove.btor2; \
	./bitr bitr-prove.btor2 -bmc 2 -O prove > bitr-prove.txt; \
	grep -q "from any state" bitr-prove.txt && { echo "$@: bitr proves a counter safe that reaches 13 from 11"; exit 1; }; \
	grep "bound of 2 instructions reached" bitr-prove.txt && \
	./bitr bitr-prove.btor2 -bmc 20 -O prove | grep "bad x-is-13 after 3 instructions" || \
	  { echo "$@: with prove bitr does not find the bad state of a counter from 11"; exit 1; }
	(cat tests/bitr-steps.btor2; echo "50 ulte 1 20 12"; echo "51 constraint 50") > bitr-prove.btor2; \
	./bitr bitr-prove.btor2 -bmc 20 -O prove | grep "from any state none after 1 good ones" || \
	  { echo "$@: the constraint is not used from any state"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 128 tests/bitr-steps.btor2 -bmc 20 -O prove | grep "from any state none after 3 good ones" || \
	  { echo "$@: bitr on mipster does not prove that the counter is never 13"; exit 1; }
	for o in "-bmc 20" "-bmc 20 -no fork" "-bmc 20 -no fork -no carry"; do \
	  ./bitr tests/bitr-hard.btor2 $$o -O prove > bitr-prove.txt; \
	  grep -q "from any state none" bitr-prove.txt && { echo "$@: with $$o bitr claims a proof that it gave up"; exit 1; }; \
	  grep "question from any state is given up at 1 steps" bitr-prove.txt && grep "bound of 20 instructions reached" bitr-prove.txt || \
	    { echo "$@: with $$o bitr does not give up a question from any state that is too hard"; exit 1; }; \
	done
	(cat tests/bitr-hard.btor2; echo "50 constd 2 13"; echo "51 eq 1 24 50"; echo "52 bad 51 z-is-13") > bitr-prove.btor2; \
	./bitr bitr-prove.btor2 -bmc 20 -no fork -O prove | grep "bad z-is-13 after 6 instructions" || \
	  { echo "$@: the bounded check does not go on where a question from any state is given up"; exit 1; }

# Lemmas by the number of steps: with frames bitr says of the counter of tests/bitr-steps.btor2 that no bad state
# is ever reached, with every switch of the words and of the loop turned around, and with -proof writes the lemmas
# as lines that may follow the model's. They are checked without frames, by the bounded check, on two models made
# of them: in the first a lemma that no initial state violates, in the second a step from any state in which the
# lemmas hold, which is not bad, into one in which they do not; neither may have a bad state, and with a lemma
# less one has. The same with tests/bitr-pair.btor2, where a lemma is that two words are equal, with conditions.
# A counter that starts at 11 reaches 13: frames says after how many steps, and the bounded check
# finds it there; with a bound too small for it nothing is claimed. And frames runs on mipster.
frames-initially := awk -v kind=0
frames-step      := awk -v kind=1
frames-claim     := '\
	  $$1 == ";" { if ($$3 == "lemmas:") all = $$4; next } \
	  $$2 == "bad" { bads[++n] = $$3; next } \
	  $$2 == "init" && kind == 1 { next } \
	  FNR != NR && FNR == 1 { bit = $$1 } \
	  { print } \
	  function line(text) { print ++nid, text; return nid } \
	  END { \
	    nid = all; \
	    fails = line("not " bit " " all); \
	    if (kind == 0) { line("bad " fails); exit } \
	    one = line("one " bit); zero = line("zero " bit); \
	    first = line("state " bit); line("init " bit " " first " " one); line("next " bit " " first " " zero); \
	    later = line("not " bit " " first); \
	    line("constraint " line("or " bit " " later " " all)); \
	    bad = bads[1]; for (i = 2; i <= n; i++) bad = line("or " bit " " bad " " bads[i]); \
	    line("bad " line("or " bit " " line("and " bit " " first " " bad) " " line("and " bit " " later " " fails))) \
	  }'

frames: bitr selfie
	safe="no bad state is reached after any number of instructions"; \
	for m in tests/bitr-steps.btor2 tests/bitr-pair.btor2; do for o in "" "-no fork" "-no carry" "-no fold" "-no hash" "-no choice" "-O ask" "-no jump" "-no learn" "-no reduce" "-no watch" "-no propagate" "-no branch" "-no phase" "-no restart" "-no reach" "-O pure" "-no conditions"; do \
	  ./bitr $$m -bmc 1000 -O frames -proof bitr-frames-proof.btor2 $$o | grep -q "$$safe" || \
	    { echo "$@: with $$o bitr does not prove by lemmas that no state of $$m is bad"; exit 1; }; \
	  $(frames-initially) $(frames-claim) $$m bitr-frames-proof.btor2 > bitr-frames.btor2; \
	  ./bitr bitr-frames.btor2 -bmc 1 | grep -q "bound of 1 instructions reached" || \
	    { echo "$@: with $$o a lemma does not hold initially"; exit 1; }; \
	  $(frames-step) $(frames-claim) $$m bitr-frames-proof.btor2 > bitr-frames.btor2; \
	  ./bitr bitr-frames.btor2 -bmc 2 | grep -q "bound of 2 instructions reached" || \
	    { echo "$@: with $$o the lemmas are not kept by a step, or allow a bad state"; exit 1; }; \
	  echo "$@: $$m with $${o:-all switches as they are} $$(sed -n 's/^; \(.* lemmas\):.*/\1/p' bitr-frames-proof.btor2), checked"; \
	done; done
	./bitr tests/bitr-pair.btor2 -bmc 50 -O frames -proof bitr-frames-proof.btor2 | grep "by 2 lemmas" && grep " eq " bitr-frames-proof.btor2 || \
	  { echo "$@: that two words are equal is not one lemma"; exit 1; }
	./bitr tests/bitr-steps.btor2 -bmc 50 -O frames -proof bitr-frames-proof.btor2 > /dev/null; \
	all=$$(sed -n 's/^; .* lemmas: //p' bitr-frames-proof.btor2); \
	sed "s/^$$all and \([0-9]*\) [0-9]* \([0-9]*\)$$/$$all and \1 \2 \2/" bitr-frames-proof.btor2 > bitr-frames-less.btor2; \
	$(frames-step) $(frames-claim) tests/bitr-steps.btor2 bitr-frames-less.btor2 > bitr-frames.btor2; \
	./bitr bitr-frames.btor2 -bmc 2 | grep -q ": bad " || \
	  { echo "$@: the check of a proof does not see that a lemma is missing"; exit 1; }
	./bitr tests/bitr-steps.btor2 -bmc 2 -O frames > bitr-frames.txt; \
	grep -q "any number" bitr-frames.txt && { echo "$@: bitr claims a proof with a bound that is too small for it"; exit 1; }; \
	grep "bound of 2 instructions reached" bitr-frames.txt
	sed 's/^10 constd 2 0/10 constd 2 11/' tests/bitr-steps.btor2 > bitr-frames.btor2; \
	./bitr bitr-frames.btor2 -bmc 2 -O frames | grep "bound of 2 instructions reached" && \
	for o in "" "-no fork" "-no fold" "-no learn"; do \
	  ./bitr bitr-frames.btor2 -bmc 20 -O frames $$o > bitr-frames.txt; \
	  grep "a bad state is reached after 3 instructions, says frames" bitr-frames.txt && grep "bad x-is-13 after 3 instructions" bitr-frames.txt || \
	    { echo "$@: with $$o bitr does not find the bad state of a counter from 11"; exit 1; }; \
	done
	(cat tests/bitr-steps.btor2; echo "50 ulte 1 20 12"; echo "51 constraint 50") > bitr-frames.btor2; \
	./bitr bitr-frames.btor2 -bmc 20 -O frames | grep "no bad state is reached after any number of instructions" || \
	  { echo "$@: the constraint is not used"; exit 1; }
	for o in "" "-no fork" "-no fork -no carry"; do \
	  ./bitr tests/bitr-hard.btor2 -bmc 20 $$o -O frames > bitr-frames.txt; \
	  grep -q "any number" bitr-frames.txt && { echo "$@: with $$o bitr claims a proof that it gave up"; exit 1; }; \
	  grep "frames is given up" bitr-frames.txt && grep "bound of 20 instructions reached" bitr-frames.txt || \
	    { echo "$@: with $$o bitr does not give up a question that is too hard"; exit 1; }; \
	done
	(cat tests/bitr-hard.btor2; echo "50 constd 2 13"; echo "51 eq 1 24 50"; echo "52 bad 51 z-is-13") > bitr-frames.btor2; \
	./bitr bitr-frames.btor2 -bmc 20 -no fork -O frames > bitr-frames.txt; \
	grep "frames is given up" bitr-frames.txt && grep "bad z-is-13 after 6 instructions" bitr-frames.txt || \
	  { echo "$@: the bounded check does not go on where frames is given up"; exit 1; }
	sed 's/^12 constd 2 10/12 constd 2 200/; s/^13 constd 2 13/13 constd 2 100/' tests/bitr-steps.btor2 > bitr-frames.btor2; \
	for o in "" "-no fork" "-no conditions"; do \
	  ./bitr bitr-frames.btor2 -bmc 20 -O frames -O again $$o > bitr-frames.txt; \
	  grep "bound of 20 instructions reached with" bitr-frames.txt && \
	  grep "a bad state is reached after 101 instructions, says frames, beyond the bound of 20" bitr-frames.txt && \
	  grep "bad x-is-13 after 101 instructions" bitr-frames.txt || \
	    { echo "$@: with $$o frames does not go on at its bound"; exit 1; }; \
	done; \
	./bitr bitr-frames.btor2 -bmc 200 | grep "bad x-is-13 after 101 instructions" || \
	  { echo "$@: the bad state beyond the bound is none"; exit 1; }
	printf '1 sort bitvec 1\n2 sort bitvec 8\n3 constd 2 7\n4 state 2 a\n5 state 2 b\n6 input 2 c\n7 state 2 d\n8 init 2 4 3\n9 add 2 4 6\n10 next 2 4 9\n11 xor 2 5 7\n12 next 2 5 11\n13 ulte 1 6 3\n14 constraint 13\n15 constd 2 40\n16 eq 1 4 15\n17 constd 2 99\n18 eq 1 5 17\n19 and 1 16 18\n20 bad 19 a-is-40\n' > bitr-frames.btor2; \
	for o in "" "-no fork" "-no fold" "-no hash" "-no choice" "-no conditions" "-no reach"; do \
	  ./bitr bitr-frames.btor2 -bmc 20 -O frames $$o > bitr-frames.txt; \
	  n=$$(sed -n 's/.*a bad state is reached after \([0-9]*\) instructions, says frames.*/\1/p' bitr-frames.txt); \
	  [ -n "$$n" ] && [ "$$n" -ge 6 ] && grep "bad a-is-40 after $$n instructions" bitr-frames.txt || \
	    { echo "$@: with $$o the run that frames found, with inputs and open states, is none"; exit 1; }; \
	done; \
	./bitr bitr-frames.btor2 -bmc 20 | grep "bad a-is-40 after 6 instructions" || \
	  { echo "$@: the bounded check does not find the run with inputs and open states"; exit 1; }
	./bitr tests/bitr-steps.btor2 -bmc 2 -O frames -O again | grep "no bad state is reached after any number of instructions" || \
	  { echo "$@: frames goes on at its bound and proves nothing"; exit 1; }
	sed 's/^2 sort bitvec 16/2 sort bitvec 9/; s/^40 add 2 22 24/40 add 2 22 20/; s/^43 mul 2 20 24/43 mul 2 20 20/' tests/bitr-hard.btor2 > bitr-frames.btor2; \
	./bitr bitr-frames.btor2 -bmc 5 -no fork -O frames -O again > bitr-frames.txt; \
	grep "the turn of frames is over" bitr-frames.txt && grep "bound of 5 instructions reached" bitr-frames.txt && \
	grep "frames goes on without a bound" bitr-frames.txt && grep "any number" bitr-frames.txt || \
	  { echo "$@: frames does not go on at the bound of the bounded check"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 128 tests/bitr-pair.btor2 -bmc 20 -O frames | grep "no bad state is reached after any number of instructions" || \
	  { echo "$@: bitr on mipster does not prove that two counters are equal"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 128 tests/bitr-steps.btor2 -bmc 20 -O frames | grep "no bad state is reached after any number of instructions" || \
	  { echo "$@: bitr on mipster does not prove that the counter is never 13"; exit 1; }

# Turns: frames and the bounded check of a bitr whose first turn is not 600 million units of work but 1,000 or
# 30,000 are interrupted many times. The two counters that are equal and the one that is never 13 are proved, by
# lemmas of several turns that a bitr without turns confirms; that x * (y + z) is x * y + x * z for any x, y, and z,
# where frames and the bounded check each have one hard question; and the factors of a number are found. On mipster
# as well, with the same measures as with gcc.
turns-hard = sed '/^2[135] init/d; s/^2 sort bitvec 16/2 sort bitvec $(1)/' tests/bitr-hard.btor2

turns: bitr selfie
	for w in 1000 30000; do \
	  sed "s/^uint64_t FRAMES_WORK = [0-9]*;/uint64_t FRAMES_WORK = $$w;/" tools/bitr.c > bitr-turns.c; \
	  grep -q "^uint64_t FRAMES_WORK = $$w;" bitr-turns.c || { echo "$@: the first turn is as long as it was"; exit 1; }; \
	  $(CC) $(CFLAGS) --include selfie.h --include tools/btor2.h bitr-turns.c -o bitr-turns || exit 1; \
	  for o in "" "-no fork" "-no fork -no carry" "-no reach" "-no conditions" "-no learn" "-no jump"; do \
	    for m in tests/bitr-steps.btor2 tests/bitr-pair.btor2; do \
	      ./bitr-turns $$m -bmc 20 -O frames -O again -proof bitr-frames-proof.btor2 $$o | grep -q "no bad state is reached after any number of instructions, by" || \
	        { echo "$@: with $$o and $$w units bitr does not prove $$m"; exit 1; }; \
	      $(frames-initially) $(frames-claim) $$m bitr-frames-proof.btor2 > bitr-turns.btor2; \
	      ./bitr bitr-turns.btor2 -bmc 1 | grep -q "bound of 1 instructions reached" || \
	        { echo "$@: with $$o a lemma does not hold initially"; exit 1; }; \
	      $(frames-step) $(frames-claim) $$m bitr-frames-proof.btor2 > bitr-turns.btor2; \
	      ./bitr bitr-turns.btor2 -bmc 2 | grep -q "bound of 2 instructions reached" || \
	        { echo "$@: with $$o the lemmas are not kept by a step, or allow a bad state"; exit 1; }; \
	    done; \
	    $(call turns-hard,4) > bitr-turns.btor2; \
	    ./bitr-turns bitr-turns.btor2 -bmc 3 -O frames -O again $$o > bitr-turns.txt; \
	    n=$$(grep -c "the turn of frames is over" bitr-turns.txt); \
	    grep -q "any number of instructions" bitr-turns.txt && [ $$n -ge 2 ] || \
	      { echo "$@: with $$o and $$w units a question that is interrupted is not answered"; exit 1; }; \
	    ($(call turns-hard,16) | sed '/^4[56] /d'; echo "50 constd 2 60491"; echo "51 eq 1 42 50"; echo "52 ugt 1 20 11"; echo "53 ugt 1 22 11"; \
	      echo "54 constd 2 256"; echo "55 ult 1 20 54"; echo "56 ult 1 22 54"; echo "57 and 1 51 52"; echo "58 and 1 53 55"; echo "59 and 1 57 58"; \
	      echo "60 and 1 59 56"; echo "61 bad 60 factors") > bitr-turns.btor2; \
	    ./bitr-turns bitr-turns.btor2 -bmc 3 -O frames -O again $$o | grep -q "bad factors after 1 instructions" || \
	      { echo "$@: with $$o and $$w units the factors of 60491 are not found"; exit 1; }; \
	    echo "$@: $$w units first, with $${o:-all switches as they are}: proofs checked, $$n turns of frames for a hard question"; \
	  done; \
	done
	sed "s/^uint64_t FRAMES_WORK = [0-9]*;/uint64_t FRAMES_WORK = 1000;/" tools/bitr.c > bitr-turns.c; \
	$(CC) $(CFLAGS) --include selfie.h --include tools/btor2.h bitr-turns.c -o bitr-turns; \
	$(call turns-hard,3) > bitr-turns.btor2; \
	for m in tests/bitr-pair.btor2 bitr-turns.btor2; do \
	  a=$$(./bitr-turns $$m -bmc 3 -no fork -O frames -O again | sed -n 's/.*: measure: //p'); \
	  b=$$(./selfie -c selfie.h tools/btor2.h bitr-turns.c -m 128 $$m -bmc 3 -no fork -O frames -O again | sed -n 's/.*: measure: //p'); \
	  [ -n "$$a" ] && [ "$$a" = "$$b" ] || { echo "$@: gcc has $$a and mipster $$b on $$m"; exit 1; }; echo "$@: $$a, on mipster as well"; \
	done

# The cone: a state that no bad state and no constraint depends on is not stepped. Next to the counter of
# tests/bitr-steps.btor2 there is a word that is squared in every step and that nothing reads: with cone
# the answers are those without, and less is kept. If a bad state depends on the word, or a constraint does,
# or another state that one depends on does, it is stepped; and a run in which only the word still changes says that it halts but
# for such states.
cone-word := '50 sort bitvec 16\n51 state 50 unread\n52 one 50\n53 init 50 51 52\n54 mul 50 51 51\n55 inc 50 54\n56 next 50 51 55\n57 constd 50 677\n58 eq 1 51 57\n'

cone: bitr selfie
	(cat tests/bitr-steps.btor2; printf $(cone-word)) > bitr-cone.btor2; \
	kept() { sed -n 's/.* work, \([0-9]*\) kept/\1/p' $$1; }; \
	for o in "-bmc 20" "-bmc 20 -no fork" "-bmc 20 -no fork -no carry" "-bmc 20 -no fold" "-bmc 20 -O prove" "-bmc 20 -O frames"; do \
	  ./bitr bitr-cone.btor2 $$o > bitr-cone.txt; ./bitr bitr-cone.btor2 $$o -no cone > bitr-cone-all.txt; \
	  a=$$(grep "bound of\|any number\|from any state" bitr-cone.txt); b=$$(grep "bound of\|any number\|from any state" bitr-cone-all.txt); \
	  [ -n "$$a" ] && [ "$$a" = "$$b" ] || { echo "$@: with $$o the answer is another one with cone"; exit 1; }; \
	  [ $$(kept bitr-cone.txt) -lt $$(kept bitr-cone-all.txt) ] || { echo "$@: with $$o a word that nothing reads is kept"; exit 1; }; \
	  echo "$@: with $$o $$(kept bitr-cone.txt) words are kept, and $$(kept bitr-cone-all.txt) without cone"; \
	done
	for l in "59 bad 58 it-is-677" "59 not 1 58\n60 constraint 59\n61 constd 50 26\n62 eq 1 51 61\n63 bad 62 it-is-26" "59 state 1 seen\n60 zero 1\n61 init 1 59 60\n62 next 1 59 58\n63 bad 59 it-was-677"; do \
	  (cat tests/bitr-steps.btor2; printf $(cone-word); printf "$$l\n") > bitr-cone.btor2; \
	  for o in "" "-no fork" "-O prove" "-O frames"; do \
	    a=$$(./bitr bitr-cone.btor2 -bmc 20 $$o | grep ": bad "); b=$$(./bitr bitr-cone.btor2 -bmc 20 $$o -no cone | grep ": bad "); \
	    [ -n "$$a" ] && [ "$$a" = "$$b" ] || { echo "$@: with $$o a bad state that depends on the word is not found"; exit 1; }; \
	  done; echo "$$a"; \
	done
	(sed 's/^33 next 2 20 32/33 next 2 20 20/' tests/bitr-steps.btor2; printf $(cone-word)) > bitr-cone.btor2; \
	./bitr bitr-cone.btor2 -bmc 20 | grep "halted after 1 instructions .*, but for states that none depends on" && \
	./bitr bitr-cone.btor2 -bmc 20 -no cone | grep "bound of 20 instructions reached" || \
	  { echo "$@: a run in which only the word changes is not said to halt but for it"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 128 bitr-cone.btor2 -bmc 20 | grep "but for states that none depends on" || \
	  { echo "$@: bitr on mipster steps a word that nothing reads"; exit 1; }

# A cut: tests/bitr-loop.btor2 is a loop that is passed up to 2^32 times, so that no bound decides it. With
# its lemma and a cut at the head of the loop, bitr goes on from any state that the lemma allows, finds the
# lemma kept by a pass and no bad state, and says that none is reached however often the loop is passed. A
# lemma that does not hold at the head, one that a pass does not keep, and one that says too little are each
# said to be that. With words of 8 bits the reference counts no bad world; and the cut runs on mipster.
# Where the cut is, and which words a pass writes, bitr says with -loops. tests/bitr-loops.btor2 is a loop in
# a loop: a cut at the outer head alone leaves the inner loop to be unrolled; a cut at each head, or one at
# the inner head, which every way around passes, does; with words of 4 bits the reference counts no bad world.
cut-lemma := at-0-a-is-twice-i-and-i-is-at-most-n

cut: bitr selfie
	./bitr tests/bitr-loop.btor2 -bmc 300 | grep "bound of 300 instructions reached" || { echo "$@: the loop is decided within a bound"; exit 1; }
	./bitr tests/bitr-loop.btor2 -bmc 20 -loops pc > bitr-cut.txt; \
	grep -q "loop: a path is at pc = 0 (0x0) again, 2 instructions after it was there" bitr-cut.txt && \
	grep -q "loop:   i, was 0, is 1$$" bitr-cut.txt && grep -q "loop:   a, was 0, is 2$$" bitr-cut.txt && grep "loop:   n$$" bitr-cut.txt || \
	  { echo "$@: bitr does not say where the loop is, that a pass writes i and a, and that it reads n"; exit 1; }
	grep -q "loop: a path is at pc = 0 (0x0) once more" bitr-cut.txt && grep -q "loop:   i, was 1, is 2$$" bitr-cut.txt && grep "loop:   a, was 2, is 4$$" bitr-cut.txt || \
	  { echo "$@: bitr does not say what a second pass writes"; exit 1; }
	./bitr tests/bitr-loop.btor2 -bmc 1000 -cut pc 0 > bitr-cut.txt; \
	grep -q "at pc = 0 a pass writes 2 words" bitr-cut.txt && grep "none is, however often the loop is passed" bitr-cut.txt || \
	  { echo "$@: with the lemma and the cut bitr does not say that no bad state is reached"; exit 1; }
	sed 's/^91 eq 1 32 90/91 eq 1 32 31/' tests/bitr-loop.btor2 > bitr-cut.btor2; \
	./bitr bitr-cut.btor2 -bmc 1000 -cut pc 0 | grep "a lemma does not hold when the loop is first at pc = 0" || \
	  { echo "$@: a lemma that does not hold at the head is not said to"; exit 1; }
	sed 's/^92 ulte 1 31 30/92 ulte 1 31 11/; s/^93 and 1 91 92/93 and 1 92 92/' tests/bitr-loop.btor2 > bitr-cut.btor2; \
	./bitr bitr-cut.btor2 -bmc 1000 -cut pc 0 > bitr-cut.txt; \
	grep -q "lemma $(cut-lemma) is not kept by a pass from pc = 0" bitr-cut.txt && grep -q "state i = 1$$" bitr-cut.txt && \
	grep "the lemmas are not kept by the loop at pc = 0" bitr-cut.txt || \
	  { echo "$@: a lemma that a pass does not keep is not said to be that, from i = 1"; exit 1; }
	sed 's/^93 and 1 91 92/93 and 1 92 92/' tests/bitr-loop.btor2 > bitr-cut.btor2; \
	./bitr bitr-cut.btor2 -bmc 1000 -cut pc 0 > bitr-cut.txt; \
	grep -q "state i = [0-9]*$$" bitr-cut.txt && grep "the lemmas allow a state at pc = 0 from which a bad state is reached" bitr-cut.txt || \
	  { echo "$@: a lemma that says too little is not said to, with the state that it allows"; exit 1; }
	sed 's/^2 sort bitvec 32/2 sort bitvec 8/' tests/bitr-loop.btor2 > bitr-cut.btor2; \
	./bitr bitr-cut.btor2 -k 1000 -over n 0 8 | grep ": count 0 of 256 worlds" || { echo "$@: with 8 bits the reference counts a bad world"; exit 1; }
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -m 128 tests/bitr-loop.btor2 -bmc 1000 -cut pc 0 | grep "none is, however often the loop is passed" || \
	  { echo "$@: bitr on mipster does not say that no bad state is reached"; exit 1; }
	./bitr tests/bitr-loops.btor2 -bmc 40 -loops pc > bitr-cut.txt; \
	grep -q "loop: a path is at pc = 0 (0x0) again" bitr-cut.txt && grep "loop: a path is at pc = 2 (0x2) again" bitr-cut.txt || \
	  { echo "$@: bitr does not say where the two loops are"; exit 1; }
	[ $$(sed -n '/pc = 2 (0x2) again/,/loop: a path/p' bitr-cut.txt | grep -c "loop:   n$$") = 0 ] || \
	  { echo "$@: the inner loop is said to read n, which it does not"; exit 1; }
	./bitr tests/bitr-loops.btor2 -bmc 300 -cut pc 0 | grep "paths are at the bound" || \
	  { echo "$@: a cut at the head of the outer loop alone decides the loop in it"; exit 1; }
	./bitr tests/bitr-loops.btor2 -bmc 1000 -cut pc 0 -cut pc 2 > bitr-cut.txt; \
	grep -q "more words are written by a loop around it" bitr-cut.txt && grep "none is, however often the loops are passed" bitr-cut.txt || \
	  { echo "$@: with a cut at each head bitr does not say that no bad state is reached"; exit 1; }
	./bitr tests/bitr-loops.btor2 -bmc 1000 -cut pc 2 | grep "none is, however often the loop is passed" || \
	  { echo "$@: a cut at the head of the inner loop, which every way around passes, does not do"; exit 1; }
	sed 's/^96 eq 1 34 91/96 eq 1 34 35/' tests/bitr-loops.btor2 > bitr-cut.btor2; \
	./bitr bitr-cut.btor2 -bmc 1000 -cut pc 0 -cut pc 2 | grep "the lemmas are not kept by the loop" || \
	  { echo "$@: with two cuts a lemma that is not kept is not said to be that"; exit 1; }
	sed 's/^2 sort bitvec 32/2 sort bitvec 4/' tests/bitr-loops.btor2 > bitr-cut.btor2; \
	./bitr bitr-cut.btor2 -k 2000 -over n 0 4 -over m 0 4 | grep ": count 0 of 256 worlds" || { echo "$@: with 4 bits the reference counts a bad world"; exit 1; }

# The same on a binary, from what bitr says alone: tests/bitr-loop.c is a loop of up to 2^64 passes. From the
# report of -loops on rotor's model of it, the head of the loop, the two elements of the stack that a pass
# writes, from 0 to 1 and from 0 to 2, and the one that it reads and that is not one value, the lemma that
# the second is twice the first and the first at most the third is written as lines of the model, with the
# nids and sorts that the model has for the program counter and the stack; with it and a cut at the head
# no bad state is reached however often the loop is passed.
cut-binary: bitr selfie rotor
	./selfie -c tests/bitr-loop.c -o tests/bitr-loop.m > /dev/null && \
	./rotor -l tests/bitr-loop.m - 0 $(model-options) -bytestoread 8 -riscuonly > /dev/null || exit 1; \
	m=tests/bitr-loop-rotorized-riscuonly.btor2; \
	./bitr $$m -l tests/bitr-loop.m -bmc 300 -loops core-0-pc > bitr-cut.txt; \
	i=$$(sed -n 's/.*loop:   core-0-loaded-stack-segment\[\([0-9]*\)\], was 0, is 1$$/\1/p' bitr-cut.txt | head -1); \
	a=$$(sed -n 's/.*loop:   core-0-loaded-stack-segment\[\([0-9]*\)\], was 0, is 2$$/\1/p' bitr-cut.txt | head -1); \
	n=$$(sed -n 's/.*loop:   core-0-loaded-stack-segment\[\([0-9]*\)\]$$/\1/p' bitr-cut.txt | head -1); \
	head=$$(awk '/loop: a path is at core-0-pc = / { h = $$0; sub(/.*core-0-pc = /, "", h); sub(/ .*/, "", h) } /, was 0, is 2$$/ { print h; exit }' bitr-cut.txt); \
	[ -n "$$i" ] && [ -n "$$a" ] && [ -n "$$n" ] && [ -n "$$head" ] || \
	  { echo "$@: bitr does not say the head of the loop ($$head) and the words it writes ($$i, $$a) and reads ($$n)"; exit 1; }; \
	pc=$$(sed -n 's/^\([0-9]*\) state [0-9]* core-0-pc .*/\1/p' $$m); \
	word=$$(sed -n 's/^[0-9]* state \([0-9]*\) core-0-pc .*/\1/p' $$m); \
	stack=$$(sed -n 's/^\([0-9]*\) state [0-9]* core-0-loaded-stack-segment .*/\1/p' $$m); \
	sort=$$(sed -n 's/^[0-9]* state \([0-9]*\) core-0-loaded-stack-segment .*/\1/p' $$m); \
	index=$$(sed -n "s/^$$sort sort array \([0-9]*\) .*/\1/p" $$m); \
	cp $$m bitr-cut.btor2; \
	printf '90000 constd %s %s\n90001 eq 1 %s 90000\n90002 constd %s %s\n90003 constd %s %s\n90004 constd %s %s\n' \
	  $$word $$head $$pc $$index $$a $$index $$i $$index $$n >> bitr-cut.btor2; \
	printf '90005 read %s %s 90002\n90006 read %s %s 90003\n90007 read %s %s 90004\n90008 add %s 90006 90006\n90009 eq 1 90005 90008\n' \
	  $$word $$stack $$word $$stack $$word $$stack $$word >> bitr-cut.btor2; \
	printf '90010 ulte 1 90006 90007\n90011 and 1 90009 90010\n90012 not 1 90001\n90013 or 1 90012 90011\n90014 constraint 90013 a-is-twice-i-and-i-is-at-most-n\n' >> bitr-cut.btor2; \
	./bitr bitr-cut.btor2 -l tests/bitr-loop.m -bmc 5000 -cut core-0-pc $$head | grep "none is, however often the loop is passed" || \
	  { echo "$@: with the lemma from what -loops says and a cut at $$head bitr does not say that no bad state is reached"; exit 1; }; \
	echo "$@: the loop is at core-0-pc = $$head, writes the stack at $$i and $$a, reads it at $$n, and with the lemma no bad state is reached"

# The measure of a run is of the run and not of the build: bitr compiled by gcc and by selfie prints the
# same three numbers, on the running example with and without the loop, on a formula, and on a model of a
# binary; and on mipster, where every instruction is counted, a unit of work is between 200 and 2000
# instructions on all of them, so that work is time, within a factor of ten, without a clock.
measure: bitr selfie rotor
	./selfie -c selfie.h tools/btor2.h tools/bitr.c -o bitr.m > /dev/null
	b=examples/symbolic/division-by-zero-3-35; \
	./selfie -c $$b.c -o $$b.m > /dev/null && \
	./rotor -l $$b.m - 0 $(model-options) -riscuonly > /dev/null || exit 1; \
	check() { \
	  native=$$(./bitr "$$@" | grep -o "measure: .*"); \
	  ./selfie -l bitr.m -m 512 "$$@" > bitr-measure.txt 2>&1; \
	  [ -n "$$native" ] && [ "$$native" = "$$(grep -o "measure: .*" bitr-measure.txt)" ] || \
	    { echo "$@: on $$*, bitr by gcc has $$native and bitr by selfie has not"; exit 1; }; \
	  work=$$(echo "$$native" | sed 's/.* regions, \([0-9]*\) work.*/\1/'); \
	  instructions=$$(sed -n 's/.*summary: \([0-9]*\) executed instructions in total.*/\1/p' bitr-measure.txt); \
	  [ $$((instructions / work)) -ge 200 ] && [ $$((instructions / work)) -le 2000 ] || \
	    { echo "$@: on $$*, a unit of work is $$((instructions / work)) instructions"; exit 1; }; \
	  echo "$@: $$native, $$((instructions / work)) instructions per unit of work ($$*)"; \
	}; \
	check tests/bitr-example.btor2 -bmc 4 -count -over x 0 8 && \
	check tests/bitr-example.btor2 -bmc 4 -count -over x 0 8 -no loop && \
	check -sat examples/entropy/pigeonhole-7-6.cnf && \
	check tests/bitr-steps.btor2 -bmc 20 -O prove -no fork && \
	check tests/bitr-steps.btor2 -bmc 20 -O frames && \
	check $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000

# The map, not a check: what every switch does to the three numbers of a run, regions, work, and kept, on the
# running example, on a formula, and on models of binaries, each with all switches as they are and with one
# turned around; "-" is no answer in $(map-seconds) seconds. After the table, per switch, where turning it
# around changes a number most, down and up, as a factor of what it is by default. It fails if a switch
# changes an answer.
map-switches := -no+fork -no+cone -no+join -O+wait -no+fold -no+hash -no+cancel -O+ask -no+choice -no+loop -no+propagate -O+pure -no+learn -no+reduce -no+watch -no+branch -no+phase -no+restart -no+jump -O+carry
map-seconds  := 20
map-table    := map.txt

map: bitr selfie rotor
	echo "instance | question | switches | regions | work | kept" > $(map-table)
	rows() { \
	  name=$$1; question=$$2; shift 2; expected=; \
	  for s in default $(map-switches); do \
	    if [ $$s = default ]; then o=; else o=$$(echo $$s | tr + ' '); fi; \
	    if timeout $(map-seconds) "$$@" $$o > map.out 2>&1 && grep -q ": measure: " map.out; then \
	      case $$question in \
	        first) answer=$$(grep -c ": bad " map.out | sed 's/^[1-9][0-9]*$$/bad/') ;; \
	        whether) answer=$$(grep -o "is [un]*satisfiable" map.out | head -1) ;; \
	        *) answer=$$(grep ": count " map.out | head -1 | sed 's/^[^:]*: //; s/ to [0-9^* ]*of / of /; s/, entropy.*//') ;; \
	      esac; \
	      if [ $$s = default ]; then expected=$$answer; fi; \
	      if [ "$$answer" != "$$expected" ]; then echo "$@: $$name with $$o: $$answer, by default $$expected"; exit 1; fi; \
	      cells=$$(sed -n 's/.*: measure: \([0-9]*\) regions, \([0-9]*\) work, \([0-9]*\) kept/\1 | \2 | \3/p' map.out); \
	    else cells="- | - | -"; fi; \
	    echo "$$name | $$question | $${o:-default} | $$cells" | tee -a $(map-table); \
	  done; \
	}; \
	rows example count ./bitr tests/bitr-example.btor2 -bmc 4 -count -over x 0 8 && \
	rows pigeons-7-6 whether ./bitr -sat examples/entropy/pigeonhole-7-6.cnf && \
	rows pigeons-7-6 count ./bitr -cnf examples/entropy/pigeonhole-7-6.cnf -count && \
	rows pigeons-9-8 whether ./bitr -sat examples/yardstick/pigeonhole-9-8.cnf && \
	for x in branch-8 sum-8 factor-2; do \
	  n=$${x#*-}; b=examples/entropy/$$x; \
	  sed "s/n = 1; \/\/ size/n = $$n; \/\/ size/" examples/entropy/$${x%-*}.c > $$b.c; \
	  case $$x in factor-*) bytes=$$((2 * n)) ;; *) bytes=$$n ;; esac; \
	  ./selfie -c $$b.c -o $$b.m > /dev/null && \
	  ./rotor -l $$b.m - 0 $(model-options) -bytestoread $$bytes -riscuonly > /dev/null || exit 1; \
	  u=; i=0; while [ $$i -lt $$bytes ]; do u="$$u -over input-buffer $$i 8"; i=$$((i + 1)); done; \
	  rows $$x count ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 200000 -count $$u -zero input-buffer || exit 1; \
	done && \
	for x in division-by-zero-3-35 three-level-nested-loop-fail-1-35 recursive-fibonacci-1-10; do \
	  b=examples/symbolic/$$x; \
	  ./selfie -c $$b.c -o $$b.m > /dev/null && \
	  ./rotor -l $$b.m - 0 $(model-options) -riscuonly > /dev/null || exit 1; \
	  rows $$x first ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 5000 || exit 1; \
	done
	awk -F ' [|] ' 'NR > 1 { k = $$1 " " $$2; if ($$3 == "default") { for (i = 4; i <= 6; i++) d[k, i] = $$i } else { \
	      sw = $$3; seen[sw] = 1; if ($$4 == "-") { none[sw] = none[sw] " " $$1 } else for (i = 4; i <= 6; i++) if (d[k, i] > 0) { \
	        r = $$i / d[k, i]; if (!((sw, i) in lo) || r < lo[sw, i]) { lo[sw, i] = r; low[sw, i] = $$1 } \
	        if (!((sw, i) in hi) || r > hi[sw, i]) { hi[sw, i] = r; hiw[sw, i] = $$1 } } } } \
	  END { n[4] = "regions"; n[5] = "work"; n[6] = "kept"; \
	    for (sw in seen) { line = sw ":"; for (i = 4; i <= 6; i++) if ((sw, i) in lo) \
	      line = line sprintf(" %s x%.2g (%s) to x%.2g (%s);", n[i], lo[sw, i], low[sw, i], hi[sw, i], hiw[sw, i]); \
	      if (sw in none) line = line " no answer on" none[sw]; print line } }' $(map-table) | sort | tee -a $(map-table)

# The others: solvers and formulas that were not written for bitr, fetched from GitHub and from the Python
# package index into $(others-directory), which is not part of the repository
others-directory := others
others-seconds   := 20
others-table     := others.txt

others-tools:
	mkdir -p $(others-directory)
	[ -d $(others-directory)/kissat ] || git clone -q --depth 1 https://github.com/arminbiere/kissat $(others-directory)/kissat
	[ -x $(others-directory)/kissat/build/kissat ] || (cd $(others-directory)/kissat && ./configure > /dev/null && $(MAKE) > /dev/null)
	[ -d $(others-directory)/cadical ] || git clone -q --depth 1 https://github.com/arminbiere/cadical $(others-directory)/cadical
	[ -x $(others-directory)/cadical/build/cadical ] || (cd $(others-directory)/cadical && ./configure > /dev/null && $(MAKE) > /dev/null)
	python3 -c "import pyganak" 2> /dev/null || pip install -q pyganak

# Bitr and the others, a check and a table: on the formulas of cadical's tests bitr says satisfiable where
# kissat does, and counts what ganak counts; and on the formulas that bitr's model checker asks for factor
# with 2 and 3 bytes, the hardest it has, what kissat, cadical, and the loop take, "-" for no answer in
# $(others-seconds) seconds, which is no failure; these formulas are satisfiable, and how long a solver takes
# for one is luck, so kissat and cadical run with five seeds, and the table has the median
others: bitr selfie rotor others-tools
	echo "formula | variables | clauses | kissat | cadical | bitr whether | bitr how many | ganak agrees" > $(others-table)
	seconds() { echo $$(( ($$(date +%s%N) - $$1) / 10000000 )) | awk '{ printf "%.2f", $$1 / 100 }'; }; \
	row() { \
	  f=$$1; h=$$(grep -m1 "^p cnf" $$f); \
	  if [ $$2 = count ]; then seeds=0; else seeds="0 1 2 3 4"; fi; \
	  k=; c=; kt=; ct=; \
	  for seed in $$seeds; do \
	    t=$$(date +%s%N); o=$$(timeout $(others-seconds) $(others-directory)/kissat/build/kissat -q --seed=$$seed $$f 2> /dev/null | grep -o "^s [A-Z]*"); \
	    if [ -n "$$o" ]; then k=$$o; kt="$$kt $$(seconds $$t)"; else kt="$$kt 999999"; fi; \
	    t=$$(date +%s%N); o=$$(timeout $(others-seconds) $(others-directory)/cadical/build/cadical -q --seed=$$seed $$f 2> /dev/null | grep -o "^s [A-Z]*"); \
	    if [ -n "$$o" ]; then c=$$o; ct="$$ct $$(seconds $$t)"; else ct="$$ct 999999"; fi; \
	  done; \
	  kt=$$(echo $$kt | tr ' ' '\n' | sort -n | awk '{ a[NR] = $$1 } END { print a[int((NR + 1) / 2)] }' | sed 's/^999999$$/-/'); \
	  ct=$$(echo $$ct | tr ' ' '\n' | sort -n | awk '{ a[NR] = $$1 } END { print a[int((NR + 1) / 2)] }' | sed 's/^999999$$/-/'); \
	  t=$$(date +%s%N); b=$$(timeout $(others-seconds) ./bitr -sat $$f 2> /dev/null | grep -o "is [un]*satisfiable"); bt=$$(seconds $$t); [ -n "$$b" ] || bt=-; \
	  for o in "$$k" "$$c"; do \
	    case "$$o $$b" in \
	      "s SATISFIABLE is unsatisfiable"|"s UNSATISFIABLE is satisfiable") echo "$$f: $$o, and bitr says it $$b"; exit 1 ;; \
	    esac; \
	  done; \
	  mt=-; agrees=-; \
	  if [ $$2 = count ]; then \
	    t=$$(date +%s%N); m=$$(timeout $(others-seconds) ./bitr -cnf $$f -count 2> /dev/null | sed -n 's/.*: count \(.*\) of .* worlds.*/\1/p'); mt=$$(seconds $$t); \
	    if [ -n "$$m" ]; then \
	      agrees=$$(timeout 60 python3 tests/ganak.py $$f "$$m" 2> /dev/null | tail -1); \
	      case "$$agrees" in NO*) echo "$$f: bitr counts $$m, $$agrees"; exit 1 ;; esac; \
	    else mt=-; fi; \
	  fi; \
	  echo "$$(basename $$f .cnf) | $$(echo $$h | cut -d' ' -f3) | $$(echo $$h | cut -d' ' -f4) | $$kt | $$ct | $$bt | $$mt | $${agrees:--}" | tee -a $(others-table); \
	}; \
	for f in $(others-directory)/cadical/test/cnf/*.cnf; do row $$f count; done; \
	for n in 2 3; do \
	  b=$(others-directory)/factor-$$n; \
	  sed "s/n = 1; \/\/ size/n = $$n; \/\/ size/" examples/entropy/factor.c > $$b.c; \
	  ./selfie -c $$b.c -o $$b.m > /dev/null && \
	  ./rotor -l $$b.m - 0 $(model-options) -bytestoread $$((2 * n)) -riscuonly > /dev/null || exit 1; \
	  timeout $(others-seconds) ./bitr $$b-rotorized-riscuonly.btor2 -l $$b.m -bmc 200000 -dimacs $$b 0 > /dev/null; \
	  for f in $$b-*.cnf; do row $$f whether; done; \
	done
	awk -F ' [|] ' 'NR > 1 { n++; if ($$4 != "-") k++; if ($$5 != "-") c++; if ($$6 != "-") b++; if ($$8 == "yes") g++; \
	    if ($$4 != "-" && $$5 != "-" && $$6 != "-") { all++; ks += $$4; cs += $$5; bs += $$6 } } \
	  END { print "others: of " n " formulas kissat answers " k ", cadical " c ", bitr " b "; ganak agrees with " g " counts of bitr"; \
	        print "others: on the " all " formulas that all three answer, kissat takes " ks ", cadical " cs ", and bitr " bs " seconds" }' $(others-table) | tee -a $(others-table)

.PHONY: rev riscr-rev bennett trust riscr-model sim bmc cdcl identity reversible garbage-free bit-length count example goals prove frames turns cone cut cut-binary measure map yardstick others others-tools ledger solver words

# Run the checks of the RISC-R branch that are not too slow, one after another and after rotor-btor2:
# they share generated files, the binaries, models, and layouts of the symbolic examples and of the
# tests, so make -j must not run two of them, or one of them and rotor-btor2, at the same time
reversible: rotor-btor2 selfie selfie.h selfie-riscr.h riscr riscr.h riscr-test rotor bitr bitr.h babysat bitr-trace
	$(MAKE) rev
	$(MAKE) garbage-free
	$(MAKE) riscr-model
	$(MAKE) sim
	$(MAKE) bmc
	$(MAKE) count
	$(MAKE) ledger
	$(MAKE) solver
	$(MAKE) words
	$(MAKE) example
	$(MAKE) goals
	$(MAKE) prove
	$(MAKE) frames
	$(MAKE) turns
	$(MAKE) cone
	$(MAKE) cut
	$(MAKE) cut-binary
	$(MAKE) measure
	$(MAKE) bit-length
	$(MAKE) cdcl
	$(MAKE) identity

# Consider these targets as targets, not files
.PHONY: spike qemu assemble beator-32 rotor-32 32-bit bitwuzla beator-bitme rotor-bitme bitme extras

# Run everything that requires non-standard tools
extras: spike qemu assemble beator-32 rotor-32 32-bit bitwuzla bitme

# Run selfie on spike
spike: selfie.m selfie.s
	spike pk selfie.m -c selfie.c -o selfie-spike.m -s selfie-spike.s -m 1
	diff -q selfie.m selfie-spike.m
	diff -q selfie.s selfie-spike.s

# Run selfie on qemu usermode emulation
qemu: selfie.m selfie.s
	qemu-riscv64-static selfie.m -c selfie.c -o selfie-qemu.m -s selfie-qemu.s -m 1
	diff -q selfie.m selfie-qemu.m
	diff -q selfie.s selfie-qemu.s

# Assemble RISC-U with GNU toolchain for RISC-V
assemble: selfie.s
	riscv64-linux-gnu-as selfie.s

# Compile beator.c with selfie.h as library into 32-bit beator executable
beator-32: tools/beator.c selfie.h
	$(CC) $(32-BIT-CFLAGS) --include selfie.h $< -o $@

# Compile rotor.c with selfie.h and btor2.h as libraries into 32-bit rotor executable
rotor-32: tools/rotor.c tools/btor2.h selfie.h
	$(CC) $(32-BIT-CFLAGS) --include selfie.h --include tools/btor2.h $< -o $@

# Self-self-compile, self-execute, self-host, self-gc 32-bit selfie
32-bit: selfie-32 selfie.h selfie-gc.h tools/boehm-gc.c beator-32 rotor-32
	./selfie-32 -c selfie.c -o selfie-32.m -s selfie-32.s -m 2 -c selfie.c -o selfie-32-2-32.m -s selfie-32-2-32.s
	diff -q selfie-32.m selfie-32-2-32.m
	diff -q selfie-32.s selfie-32-2-32.s
	./selfie-32 -l selfie-32.m -m 2 -l selfie-32.m -m 1
	./selfie-32 -l selfie-32.m -m 2 -l selfie-32.m -y 1 -l selfie-32.m -y 1
	./selfie-32 -l selfie-32.m -gc -m 1 -c selfie.c
	./selfie-32 -l selfie-32.m -m 3 -l selfie-32.m -gc -y 1 -c selfie.c
	./selfie-32 -gc -c selfie.h tools/gc-lib.c -gc -m 3 -nr -c selfie.c
	./selfie-32 -c selfie-gc.h tools/boehm-gc.c -gc -m 1 -c selfie.c
	qemu-riscv32-static selfie-32.m -c selfie.c -o selfie-qemu-32.m -s selfie-qemu-32.s -m 1
	diff -q selfie-32.m selfie-qemu-32.m
	diff -q selfie-32.s selfie-qemu-32.s
	riscv64-linux-gnu-as selfie-32.s
	./beator-32 -c selfie.h tools/beator.c - 0 --check-block-access
	./rotor-32 -c selfie.h tools/btor2.h tools/rotor.c - $(rotor)

# Run bitwuzla SMT solver on SMT-LIB files generated by monster
bitwuzla: smt
	$(foreach file, $(smts-1), [ $$(bitwuzla $(file) | grep -c ^sat$$) -eq 1 ] &&) true
	$(foreach file, $(smts-2), [ $$(bitwuzla $(file) | grep -c ^sat$$) -eq 2 ] &&) true
	$(foreach file, $(smts-3), [ $$(bitwuzla $(file) | grep -c ^sat$$) -eq 3 ] &&) true

# Run bitme bounded model checker on BTOR2 files generated by beator
beator-bitme: beator-btor2
	$(foreach file, $(beators), tools/bitme.py $(file) &&) true

# Run bitme bounded model checker on BTOR2 files generated by rotor
rotor-bitme: rotor-btor2
	$(foreach file, $(rotors), tools/bitme.py $(file) &&) true
	tools/bitme.py 64-bit-riscv-machine-synthesize.btor2
	tools/bitme.py 32-bit-riscv-machine-synthesize.btor2

# Run bitme bounded model checker on BTOR2 files generated by beator and rotor
bitme: beator-bitme rotor-bitme

# Consider these targets as targets, not files
.PHONY: validator grader grade pythons

# Run everything that requires python
pythons: validator grader grade

# files where validator fails (e.g. timeout) and succeeds
failingFiles := $(wildcard examples/symbolic/*-fail-*.c)
succeedFiles := $(filter-out $(failingFiles),$(wildcard examples/symbolic/*.c))

# Run validator on *.c files in symbolic. The btormc timeout is set to 2m:
# the slowest succeeding file (recursive-ackermann) needs ~70s of btormc
# time, while the slowest failing file that *does* eventually verify
# (three-level-nested-loop-fail) needs ~7m. 2m sits comfortably between
# those bounds, so all succeedFiles verify and all failingFiles either
# fail verification or hit the btormc timeout, as required.
validator: selfie beator
	$(foreach file, $(succeedFiles), tools/validator.py -tb 2m $(file) &&) true
	$(foreach file, $(failingFiles), ! tools/validator.py -tb 2m $(file) &&) true

# Test autograder
grader: selfie
	cd grader && python3 -m unittest discover -v

# Run autograder
grade:
	grader/self.py self-compile

# Consider these targets as targets, not files
.PHONY: everything clean

# Run everything, except anything that requires python
everything: all extras

# Clean up
clean:
	rm -f *.m
	rm -f *.s
	rm -f *.smt
	rm -f *.btor2
	rm -f examples/*.m
	rm -f examples/*.s
	rm -f examples/symbolic/*.smt
	rm -f examples/symbolic/*.btor2
	rm -f examples/symbolic/*.r examples/symbolic/*.witness examples/symbolic/*.cnf examples/symbolic/*.state
	rm -f examples/symbolic/*.rle examples/symbolic/*.cells
	rm -f division-by-zero.bmc riscr-identity.txt
	rm -f tools/*.smt
	rm -f tools/*.btor2
	rm -f tests/*.m tests/riscr-test.txt
	rm -f selfie-riscr.h riscr-compound-test riscr-compound-test.txt tests/riscr-compound-*.r tests/riscr-compound-base.c
	rm -f riscr-bitlength-test riscr-bitlength-test.txt tests/riscr-bitlength-*.r tests/riscr-bitlength-*.txt tests/riscr-bitlength-*.state tests/riscr-bitlength-*.btor2
	rm -f examples/trusting-trust/honest-stamp.c examples/trusting-trust/honest-victim.c examples/trusting-trust/trojaned-victim.c examples/trusting-trust/suspect-stamp.c
	rm -f selfie selfie-32 selfie.h selfie-gc.h selfie-gc-nomain.h selfie.exe
	rm -f babysat buzzr monster beator beator-32 rotor rotor-32 riscr riscr.h riscr-test bitr
	rm -rf bitr-formulas
	rm -f bitr.h bitr-trace bitr-count.txt bitr-ledger.txt bitr.trace bitr-wrong.trace bitr-words.txt bitr-cone.txt bitr-cone-all.txt bitr-cone.btor2 yardstick.out map.out
	rm -f examples/symbolic/*.count examples/symbolic/*.worlds examples/symbolic/*.bitr examples/symbolic/*.inputs
	rm -f examples/entropy/*-*.c examples/entropy/*.m examples/entropy/*.r examples/entropy/*.btor2
	rm -f selfie-u.m selfie-r.r selfie-r.m riscr-u.m riscr-r.r riscr-r2.r