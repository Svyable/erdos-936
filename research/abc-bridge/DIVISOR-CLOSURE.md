# Mersenne divisor closure

For each d let U(d) denote the product of primes dividing 2^d-1 exactly
once, in the existing #2 definition. For n>0 the following are equivalent:

* 2^n-1 is powerful.
* For every positive d dividing n, d*U(d) divides n.

Forward: if n=d*k and a prime p occurs once in 2^d-1, then p divides
2^n-1. Powerfulness requires p^2 there. The exact LTE square-transport
lemma in #7 forces p|k. The distinct simple primes therefore have product
U(d)|k. Reverse: take d=n and cancel n, so U(n)=1; there is no simple
prime factor. This is a same-n exact characterization.

An explicit forcing chain for even n starts from 2 and forces 3, then
7, then 127, and from 14 forces 43 and from 21 forces 337. All indicated
prime divisors occur exactly once at their source exponent. Combining
the coprime factors gives 77294994|n for every positive even
powerful Mersenne exponent. This is an exclusion of infinitely many
exponents, not a finite search for counterexamples or proof of eventual
non-powerfulness.

The exact wall is prove that divisor closure of each n>1 cannot
stabilize at a finite integer (or exhibit a stabilized nontrivial n).
For a fixed n, stabilization includes d=n and is logically equivalent
to powerfulness; the characterization does not itself improve the
global non-Wieferich existence problem.

Donors: UEquivalence (#2, merged), LargestPrimeDescent (#7 at
dcefb903f314ccec755d4fa48289197e47dc90a2). Underlying LTE is classical;
no historical priority claim. Source has no admitted proof. The new
module requires its own exact-head Lean audit. No merge or registry
submission.
