# The adapter of make others to ganak, a model counter that comes as a Python
# package (pyganak): counts the worlds of a formula in DIMACS format and says
# whether that is the count bitr printed.
#
# usage: python3 tests/ganak.py formula.cnf "count as bitr prints it"
#
# prints "yes" or "NO ganak <count>"; a count of bitr is a number, 2^e, or m * 2^e

import re
import sys

from pyganak import Counter

counter = Counter()

for line in open(sys.argv[1]):
    line = line.strip()

    if not line or line[0] in "c%":
        continue

    if line.startswith("p cnf"):
        counter.new_vars(int(line.split()[2]))
    else:
        literals = [int(x) for x in line.split() if x != "0"]

        if literals or line == "0":
            counter.add_clause(literals)

count = counter.count()

theirs = sys.argv[2].strip()

m = re.fullmatch(r"(?:(\d+) \* )?2\^(\d+)", theirs)

if m:
    value = int(m.group(1) or 1) * 2 ** int(m.group(2))
elif re.fullmatch(r"\d+", theirs):
    value = int(theirs)
else:
    value = -1

if value == count:
    print("yes")
else:
    print("NO ganak", count)
