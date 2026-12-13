# Uniform cubic integration

## Exact scope

The unconditional witness theorem has no nonsquare premise. Let n>0
with 2^n-1 powerful, and let D=p^(k+1)|n dominate every prime divisor of n.
Then a prime q>D exists such that D|q-1, q^3 divides the prime-power
cyclotomic layer, and q^3 divides 2^(q-1)-1. Its order is D by the new/old
factor isolation theorem.

Define LayerCubic(q) = q prime and q^3 divides some layer at a prime-power
index. The final uniform reduction needs only boundedness of this
restricted class. If every LayerCubic q is <=B, every exceptional n>1
divides B!. Thus the eventual conjecture holds above B!+1.
Contrapositive: failure of the eventual Mersenne conjecture implies that
LayerCubic is unbounded. The boundedness itself is NOT proved here.

The previous nonsquare gap is completely discharged by the three
Dyadic modules, with the exact proof stated in DYADIC-SQUARE-GAP.md.

## Local diagnostic receipt and donor repairs

Repaired the earlier CyclotomicCubic donor: Nat.coprime_of_dvd' requires
a divisor of 1 as its output, so eliminate the contradictory prime
hypothesis; give the prime-power inequality a fully explicit natural
type before taking its strict upper bound. Removed unused/focus lint.
Neither donor mathematical statement changed.

Local diagnostic used Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The dyadic packet passed
16 named transitive standard-axiom reports. The repaired donor passed
12, and the integrated final module passed 5. The final three-module
replay used fatal warnings, returned exit 0 for each module, and had
only propext, Classical.choice, Quot.sound in every named report.
AbcBridge and LargestPrimeDescent compiled in the same local environment;
their original exact-head proof receipts are separate.

Dedicated repository CI checks all seven modules from a fresh archive
of the exact PR head, twice, against the pinned Lean 4.35.0-rc2 and
Mathlib revision. The local diagnostic alone is not this pinned gate.
No historical priority, full problem resolution, merge or registry
submission is claimed.
