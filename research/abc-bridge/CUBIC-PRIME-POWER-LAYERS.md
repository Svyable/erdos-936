# Largest prime-power obstruction: higher-order Wieferich, not ordinary Wieferich

**Written theorem (unconditional implication, not the resolution of #936):** If
(n>1) and (2^n-1) is powerful, then there exists a prime (q) such that

    q^3 | 2^(q-1)-1,
    q > max { p^v_p(n) : p prime, p | n }.

More precisely, if (P^e) is the largest of those prime powers, then
(P^e | q-1) and (q^3 | Phi_(P^e)(2)).

## Proof

Put (d=P^e), (a=2^{P^{e-1}}), and (L=1+a+...+a^{P-1}).
We have (2^d-1=(a-1)L).

1. Every prime (q|L) divides (2^d-1). By Fermat's little theorem,
   the order of 2 modulo q is a positive power of P, greater than 1;
   hence (q>P). If (q|a-1), reducing L modulo q gives (q|P),
   impossible. Consequently the order is exactly (d), and (d|q-1).
   In particular q is odd and (q>d).
2. As (d) is the largest prime-power factor of n, (q) cannot divide n.
   LTE on (d|n) gives (v_q(2^n-1)=v_q(2^d-1)=v_q(L)).
   Thus L is powerful. This transport is also proved in Lean, using the
   gcd identity instead of any external primitive-divisor theorem.
3. L is not a square. For (P=2), (e=1) gives 3; for (e>=2), (a)
   is a positive square and (a+1) lies strictly between consecutive
   squares. For odd P, the classical Nagell--Ljunggren square theorem
   (Ljunggren, 1943) says that the only square repunits with length >2
   and integral base >1 are base 3 length 5 and base 7 length 4.
   Here a is an even power of 2 (i.e. 2 to a positive integer power),
   so neither exceptional base occurs.
4. A positive powerful nonsquare integer has a prime of multiplicity
   at least three: otherwise every prime factor has multiplicity
   exactly two. Take such a q for L. As (q\nmid d), the valuation
   identity for (2^d-1) and (2^{q-1}-1) gives the cubic Wieferich
   congruence. This proves the stated theorem.

## Consequence

If all cubic Wieferich primes are <= B, then every positive powerful
Mersenne exponent divides B!: for n>1 every prime-power factor is <q<=B,
so it divides B!, and the factors are pairwise coprime. The case n=1 is
trivial. Thus infinitude of powerful Mersenne exponents implies
infinitude of **cubic** Wieferich primes. No assumption of finiteness is
made in the written implication. Finiteness itself remains unknown.

This strengthens the ordinary-Wieferich necessary condition in
https://www.erdosproblemaday.com/report/936 and the prime-exponent cubic
obstruction in repository PR #14: unbounded valuations on fixed prime
support are now also captured. The upgrade is not a proof of #936.

## Elementary square-gap donor for future Lean work

There is also a self-contained way to avoid the deep square-repunit
theorem in this special base family. Let P=2h+1, h>=1. For e=1,
L=2^P-1 is 3 mod 4. For e>=2 set x=2^(P^(e-1)); x is divisible by
4^h and x>=8. Put c_i=binom(2i,i)/4^i and

    T(x) = sum_{i=0}^h c_i x^(h-i).

The convolution sum_{i+j=k} c_i c_j=1 follows by squaring the
binomial series (1-t)^(-1/2), or by its coefficient recurrence.
Consequently T^2 contains precisely the coefficients of L in degrees
2h down through h, while all remaining coefficients are between 0
and 1. Therefore 0 <= L-T^2 <= sum_{i=0}^{h-1}x^i < x^h/(x-1).
Since T>=x^h, 0 <= sqrt(L)-T < 1/(2(x-1)).
All nonconstant terms of T are integers, since 4^h divides x.
Its constant c_h is strictly positive and <=1/2. Thus sqrt(L) lies
strictly between that integer and its successor. This proves the
special square gap using only finite coefficient algebra and elementary
inequalities. The coefficient convolution and interval transport are
not yet Lean-certified here.

## Certification scope

The Lean module proves the primitive layer order, positive powerful
nonsquare-to-cube lemma, transport, and largest-power implication
given the explicit square-gap input; it discharges that input for
p=2,3,5 by direct consecutive-square inequalities. The resulting
5-smooth theorem needs no square-gap assumption. The factorial bound
is parameterized by the local square-gap hypothesis. No external
theorem is inserted as an axiom, and the written all-prime upgrade
must not be described as end-to-end Lean-certified.

References:
- W. Ljunggren, "Noen setninger om ubestemte likninger av formen
  x^n-1/x-1=y^q", Norsk Mat. Tidsskr. 25 (1943), 17--20.
- Bugeaud and Mihailescu, "On the Nagell--Ljunggren equation",
  Math. Scand. 101 (2007), 177--183, Theorem NL(i),
  https://journals.msp.org/mscand/article/download/659/658
- Prior formalization: LargestPrimeDescent.lean and
  ForcedExponentClosure.lean, verified core at
  69d8d59499e10a9e78e2c18002e3ee88fcb3c499.

No priority claim. No ABC, finiteness of cubic Wieferich, or full
Erdős #936 discharge.
