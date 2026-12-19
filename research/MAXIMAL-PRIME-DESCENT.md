# Maximal-prime descent

Status: unconditional written proof; Lean replay and novelty audit pending. This is not a resolution of Erdős #936.

Let P(m) mean m is a positive powerful integer: every prime divisor q of m satisfies q² | m.

## Theorem
For every integer n ≥ 2, if p is the largest prime divisor of n, then P(2^n − 1) implies P(2^p − 1).

Proof. Take any prime q dividing 2^p − 1. It is odd. The multiplicative order of 2 modulo q divides p and is not 1 (otherwise q divides 2−1). Hence the order is p, so p divides q−1 and q>p. Maximality of p implies q does not divide n. Write n=pk with k positive. Put A=2^p. The identity A^k−1=(A−1)(1+A+...+A^(k−1)) holds. Modulo q the second factor is k, which is nonzero because q does not divide n. Thus q² divides A^k−1 if and only if q² divides A−1 (Euclid's lemma, applied twice or using valuations). Powerful 2^n−1 therefore implies q² divides 2^p−1. Since q was arbitrary and 2^p−1 is positive, the result follows.

## Corollaries
- No powerful Mersenne numbers with n≥2 iff no powerful Mersenne numbers with prime exponent.
- If prime-exponent exceptions are finite, every powerful Mersenne exponent n≥2 is smooth over the largest exceptional prime (if there are no exceptions, there are no such n). This alone does not imply finiteness of composite exceptions.
- The proof does not need LTE, only a geometric sum and prime divisibility cancellation.

## Lean target (specification, not a checked declaration)
`powerful_mersenne_maximal_prime_descent`: for n≥2 and prime p dividing n, with every prime divisor r of n satisfying r≤p, powerful (2^n−1) implies powerful (2^p−1).

Remaining wall: unconditional valuation-one prime existence at prime exponents, or a weaker argument sufficient for eventual finiteness. The plus and factorial families are not addressed here. No compiler exit, axiom audit, or CI result is claimed.
