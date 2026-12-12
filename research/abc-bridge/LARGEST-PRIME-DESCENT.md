# Largest-prime descent for Erdős 936

**Unconditional written reduction; Lean CI pending.** For n≥2 let q be
its largest prime divisor. If q^k divides n and 2^n−1 is powerful, then
2^(q^k)−1 is powerful.

Proof: any prime p dividing the smaller term is odd, and ord_p(2)>1
divides q^k. Therefore q divides ord_p(2), which divides p−1 by Fermat.
Thus p>q. Write n=q^k l. Since p cannot divide n, it cannot divide l.
LTE gives v_p(2^n−1)=v_p(2^(q^k)−1)+v_p(l)=v_p(2^(q^k)−1).
Powerfulness at n forces every prime of the smaller term to occur squared.

**Exact reduction:** a powerful Mersenne number with exponent at least
two exists iff one exists at a prime exponent. This is stronger than
the original eventual-finiteness question, not equivalent to it.

If only finitely many prime exponents produce powerful terms, every
nontrivial powerful exponent is smooth over the primes below the
maximum exceptional prime. This leaves a smooth-exponent obstruction,
not a finiteness theorem. No claim that the premise holds is made.

Falsifier for arbitrary divisor descent: v_3(2^2−1)=1 but
v_3(2^6−1)=2. Multipliers can erase exponent-one witnesses.

Literature boundary: classical order/LTE ingredients; related exact
valuation criterion and primitive-divisor obstruction:
https://www.erdosproblemaday.com/report/936. Original open problem:
https://www.erdosproblems.com/936. No originality, ABC resolution,
or Palomar/bounty submission claim. New Lean declarations and finite
modular checks are gated on exact-head CI; finite checks are not proof.
