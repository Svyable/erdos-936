# Cubic Wieferich obstruction (Mersenne branch)

Written unconditional implication; separate exact-head Lean check required.

**Theorem.** For any n>1 for which 2^n-1 is powerful, let p be the largest
prime factor of n. There exists a prime q>p such that p divides q-1,
q is 7 mod 8, and

  q^3 | 2^p-1,     q^3 | 2^(q-1)-1.

Proof:
1. Largest-prime descent (#7) implies 2^p-1 is powerful.
2. It is 3 mod 4. In a powerful integer that is 3 mod 4, not every
   prime 3 mod 4 can have even valuation. At least one has odd
   valuation >=3. Thus a prime q=3 mod 4 has cube dividing 2^p-1.
3. FLT and the Mersenne gcd identity imply p | q-1: otherwise the gcd
   of p and q-1 is 1, so q divides 2^1-1=1. In particular q>p.
4. The case p=2 is impossible since 2^2-1=3 is not powerful. Hence p
   is odd. The congruence 2^p=1 mod q makes 2 a square mod q (the
   square of 2^((p+1)/2)). The supplementary law of quadratic
   reciprocity forces q=1 or 7 mod 8; q=3 mod 4 selects 7 mod 8.
5. Since p | q-1, 2^p-1 divides 2^(q-1)-1, so the cube transfers.

The exact sufficient remaining wall is the nonexistence of base-2
cube-Wieferich primes in this residue class (and more narrowly, with
a prime order). This is not known; the implication does NOT establish
that wall. Even nonexistence of any nontrivial powerful Mersenne
number is stronger than the requested eventual finiteness. The
prime residue and cube requirements are genuine extra structure.

Boundary: 9 is powerful and cube-free, so the mod-4 hypothesis in
step 2 is necessary. Existing plus-sign work has related cube
obstructions: Yi Yu, aiXiv:2612.01025. The order/Wieferich transfer
is classical (e.g. https://t5k.org/notes/proofs/SquareMerDiv.html).
The precise residue and largest-prime combination is the target
here; no priority claim.

Source: LargestPrimeDescent.lean at
dcefb903f314ccec755d4fa48289197e47dc90a2, and Mathlib supplementary
quadratic reciprocity. No ABC assumption, no full #936 resolution,
no registry action.
