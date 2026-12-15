# Primitive-divisor capacity collapse and full-order witnesses

Let n>1 with 2^n-1 powerful, W(n) the external Wieferich prime factors
as in #22, and I(n) its eligible internal prime reservoir. Then

  tau(n)-1-1_{6|n} <= |I(n)| + |W(n)|
  |W(n)| >= tau(n)-omega(n)-1_{6|n}.

The second bound is expressed in Lean with natural subtraction to
avoid a negative-cardinality convention. The entire internal
multiplicity budget of #22 is removed. Every d>1 dividing n except
6 can choose a primitive prime factor of Phi_d(2), hence no two
indices choose the same prime. An internal primitive prime consumes
only one slot. The least internal prime is not eligible.

**Full-order consequence.** Every exceptional n>1 has a prime q>n
outside its support, with ord_q(2)=n and q^2 dividing both Phi_n(2)
and 2^(q-1)-1. The index n=6 itself is not exceptional because
7 divides 63 only once. Consequently every finite family S of
exceptional exponents injects into equally many distinct Wieferich
primes with orders in S. Failure of eventual nonpowerfulness would
force unbounded full exceptional orders among Wieferich primes.

## Classical bridge, proved locally rather than assumed

If q|Phi_d(2) and q|d, then q is the largest prime factor of d by
d=q^v ord_q(2) and ord_q(2)|q-1. Its multiplicity is exactly one:
write d=q*t with ord_q(2)|t. The product Phi_d(2)(2^t-1) divides
2^d-1, since t is a proper divisor and its cyclotomic factors are
disjoint from Phi_d. LTE gives v_q(2^d-1)=v_q(2^t-1)+1. Thus a
layer with no primitive primes must equal the largest prime factor q.

For a non-prime-power index d>1, Phi_d(1)=1. For each primitive
complex root z, put x=|1-z|^2. Since |z|=1,
|2-z|^2=1+2x and (1+2x)^3-27x^2=(x-1)^2(8x+1)>=0.
Multiply across the primitive roots to obtain
3^phi(d) <= Phi_d(2)^2. If the layer equals q and q>=5,
phi(d)>=q-1 and q^2<3^(q-1), a contradiction.
For q=3 its order is 2, so d=2*3^j; unless d=6,
phi(d)>=6 and again the lower bound contradicts Phi_d(2)=3.
Prime-power indices already have primitive factors by #19/#20.
This proves the complete base-two primitive existence theorem.

Bang (1886), Zsigmondy (1892), and Birkhoff–Vandiver (1904) are
classical antecedents. The norm comparison is also used in the
public ATLAS proof MathlibExt/NumberTheory/BangZsigmondy.lean
(blob 2f3f3425129bfb6904594f87122d1a735766a887); the local
base-two proof is independently implemented using existing
repository lemmas, with no ATLAS source or theorem imported.
See https://mathworld.wolfram.com/ZsigmondyTheorem.html and
https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BangZsigmondy.lean.
No claim of priority for the classical theorem or new packing
application is made.

## Verification

Donor #22 exact head 25f7adc531f3abd68eed1bbfaf447479e211b339
has three successful pinned CI workflows. PrimitiveGap at
5110609b52f1674bf45ea9e71e705cade054c8a3 and BangBaseTwo at
115fd110a3724d819b8ecbc5b3150e61abdd5c8e were replayed locally
with Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Both exit 0 with fatal warnings; fourteen named reports use only
propext, Classical.choice, Quot.sound. A pinned two-pass CI
rebuild of the entire dependency chain is configured separately.

This closes the primitive-divisor formalization gap and tightens
the necessary conditions for exceptional exponents. It does not
bound the number of full-order Wieferich primes, prove the mixed
index nonsquare conjecture, or resolve unrestricted Erdős #936.
No merge or registry submission.
