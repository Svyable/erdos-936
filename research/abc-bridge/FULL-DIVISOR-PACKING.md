# Full divisor-count Wieferich packing

## Exact theorem

Suppose n>1 and 2^n-1 is powerful. Let tau(n) be the number of
positive divisors, Omega(n) the sum of prime multiplicities, and
omega(n) the number of distinct prime divisors. Let a be the least
prime dividing n.

Define W(n) as the finite set of prime factors q of 2^n-1 for which
q does not divide n, q^2 divides 2^(q-1)-1, and ord_q(2) divides n.
Define I(n) as the primes q dividing n for which 1<ord_q(2)|n.

Then

  tau(n)-1 <= |W(n)| + sum_{q in I(n)} (v_q(n)+1),

and, since a is not eligible,

  |W(n)| + Omega(n)+omega(n) >= tau(n)-1 + v_a(n)+1.

Equivalently |W(n)| >= tau(n)-Omega(n)-omega(n)+v_a(n).
In particular if n has three distinct prime factors each of exponent
10, tau=1331, Omega=30, omega=3, and v_a=10, so |W(n)| >=1308.
This is an implication about hypothetical exceptional exponents,
not an example of a known powerful Mersenne value.

This demand includes all mixed prime-power divisors, where a square-gap
theorem is not required. It complements, rather than replaces, the
stronger cubic demand in #21.

## Proof

For any d>1, C(d)=Phi_d(2)>1, using Mathlib's classical lower bound
on the evaluation of cyclotomic polynomials. Thus each d|n, d>1,
has some prime q dividing C(d).

The characteristic-stripped index identity is exact:

  d = q^(v_q(d)) * ord_q(2).

It follows by applying the characteristic-q cyclotomic root theorem
to d=q^j*m with q not dividing m. This classification is classical;
we do not claim its priority. It implies injectivity of the assignment
d -> (q,v_q(d)), whatever prime is chosen per layer.

If q divides n, then ord_q(2)>1 divides n and j<=v_q(n), giving at
most v_q(n)+1 internal slots, and only for q in I(n). The least
prime of n has no slot, since its nontrivial order would contain a
prime factor of n strictly smaller than it (the order divides q-1).

If q does not divide n, the index valuation j is zero and q has one
slot only. The external-square theorem of #21 gives q^2|C(d), and
d|q-1 gives q^2|2^(q-1)-1. Therefore q belongs to W(n).

Counting all d|n, d>1, gives the first inequality. Bounding I(n)
by the exponent support with its least prime removed gives the second.

## Boundary and verification

C(2)=C(6)=3 and C(18)=57=3*19, so 3 divides all three layers,
demonstrating why the two-slot bound from the
squarefree/prime-power family cannot be used for all indices.

The donor #21 needed a compiler-version repair: the strong induction
case is named ind on 4.36.0 and h on the pinned 4.35.0-rc2.
The neutral next binder was committed to #21 at
e6ff25ab397489e0d6435c614a4018712124997f; all three exact-head CI
workflows then passed.

The new FullDivisorPacking source at
30db860302151663e323c0126fe7c7ac3567387e passed the local
4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
replay, with fatal warnings, exit 0 and all ten named transitive
axiom reports restricted to propext, Classical.choice, Quot.sound.
The pinned full dependency replay and separate arithmetic checks
are configured in CI.

No bound on the global supply of Wieferich primes, novelty priority,
full Erdős #936 resolution, merge, or registry submission is claimed.
