# Cubic witness packing: quantitative strengthening

## Exact statement

Let n>1 and suppose 2^n-1 is powerful. For each prime p dividing n,
write e_p=v_p(n), Omega(n)=sum e_p, and omega(n)=the number of distinct
prime factors. Let E(n) be the finite set of primes q not dividing n
such that q^3 divides 2^n-1 and q^3 divides a prime-power cyclotomic
layer Phi_(p^j)(2) for some prime p and j>=1. Every such q is a cubic
Wieferich prime of prime-power order by #19.

Then
  |E(n)| >= 1 + sum_(p|n) (e_p-1) = Omega(n)-omega(n)+1.

More generally, for every cutoff T, the number of prime-power divisors
p^j|n with p^j>=T is at most the number of prime factors q|n with q>T
plus the number of primes q in E(n) with q>T.

In particular:
* |E(n)| >= e_p for every p|n.
* If any prime square divides n, at least two distinct external cubic
  primes are required.
* If P is the largest prime factor of n, at least e_P distinct primes
  in E(n) exceed P.

## Proof

For each prime-power divisor D=p^j|n, its cyclotomic layer C=Phi_D(2)
is nonsquare by the exact-head certified #18/#19 proof. Each prime
factor q of C has exact order D, so q>D and no prime can belong to
two different prime-power layers (even for different n).

If C has a prime factor dividing n, charge the layer to that prime.
Otherwise, every prime of C is outside n. LTE and coprimality with the
preceding layer transfer square divisibility from 2^n-1 into C.
Thus C is powerful and nonsquare, and has a prime cube divisor q.
Charge this layer to the external cubic prime q.

The chosen primes for distinct layers are necessarily distinct.
If D>=T, the charge is to a prime >T, proving the cutoff inequality.
There are Omega(n) layers. At most omega(n)-1 may be charged to
internal primes because the least prime factor of n is smaller than
every possible charged prime. Subtract to obtain the global bound.
For the largest prime P, every one of its e_P layers has order at
least P, and no internal prime is greater than P.

## Scope and verification

This is an unconditional implication under the hypothesized
powerfulness of the Mersenne value, with no distribution hypothesis
about Wieferich primes. It does not establish that E(n) is empty or
bounded uniformly, nor does it resolve Erdős #936. No priority claim.

Donor: #19, exact head 1e76e7c79755f03be7d2a60647e4c23f4c623e2f,
all four workflows green. Local Lean 4.36.0 / Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842: full new module checked with
fatal warnings, exit 0 and all 12 named axiom reports within propext,
Classical.choice and Quot.sound. Exact repository CI separately
compiles the entire dependency chain twice with the pinned toolchain.

Finite controls check exact orders, disjointness and valuations of
small cyclotomic layers. They do not establish the theorem or supply
any nontrivial powerful Mersenne example.
