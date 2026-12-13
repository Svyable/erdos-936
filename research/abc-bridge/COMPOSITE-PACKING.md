# Combined cyclotomic packing — squarefree and prime-power orders

For a powerful Mersenne value 2^n-1 with n>1, put k=omega(n), and
r=Omega(n)-omega(n). Good indices are squarefree integers d>1 or
positive prime powers. Let E(n) be the set of primes q not dividing n
with q^3 dividing the cyclotomic value Phi_d(2) for a good d|n.
They have exact order d and are cubic Wieferich primes.

**Unconditional implication**
  |E(n)| + 2(k-1) >= 2^k - 1 + r.

This simultaneously strengthens the earlier support-only bound and
keeps the repeated-prime contribution. The earlier #20 bound remains
useful for small k. Every good layer is nonsquare: for squarefree d>1
Phi_d(2) is 3 mod 4, by induction with the expansion identity
Phi_m(X^p)=Phi_mp(X)Phi_m(X), fresh p and m coprime to p;
at X=2 mod 4 the left evaluates at zero. For prime powers the fully
certified #18/#19 square-gap theorem applies.

Every layer has an internal prime q|n or, by transporting square
divisibility through the exact product of cyclotomic values and
using nonsquareness, an external cube. In characteristic q the
primitive slot is d=ord_q(2) when q does not divide d. If q divides
a good index d, it is necessarily squarefree, and the imprimitive
slot is d=q ord_q(2). Thus each internal prime can pay for at most
two layers, while each external cube can pay for only one. The least
prime dividing n can pay for neither slot: its order would have to
be a nontrivial divisor of n and of q-1, forcing a smaller prime
factor of n. The combined family contains 2^k-1 squarefree
nonunit divisors and r higher prime powers, without overlap.

**High-index consequence.** Let P bound every prime dividing n.
Every good d|n with d>P(P-1) forces a prime q>d, q not dividing n,
with q^3 dividing Phi_d(2) and 2^(q-1)-1. An internal prime can
pay only for an index at most q(q-1). This is a genuine composite
index obstruction, not a claim that all composite indices are
nonsquare or that the conjecture is solved.

Boundary: Phi_2(2)=Phi_6(2)=3, so a universal one-slot bound for an
internal prime would be false. The squarefree and higher-prime-power
families are counted without duplication. Finite controls only test
these identities and cardinalities, not hypothetical exceptions.

Donor #20 exact head a9606fd58bc8b38d9299f1366ed7e2e4382e19fd,
all three workflows green. Final CompositePacking source at
2542569ab5b9e319c501a10b13412c3ec661bed0 compiled locally with
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
fatal warnings, exit 0, all 22 named standard-only transitive
axiom lists. Pinned repository CI is a separate gate.
No priority, full conjecture resolution, registry action or merge.
