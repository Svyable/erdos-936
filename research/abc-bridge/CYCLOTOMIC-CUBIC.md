# Cyclotomic cubic frontier

## Exact unconditional written theorem

Let n>1 and suppose 2^n-1 is powerful. For any prime p and k>=0
with D=p^(k+1) dividing n and D at least every prime factor of n,
put X=2^(p^k) and C=1+X+...+X^(p-1). Then C is powerful and has
a prime cube divisor q^3 with q>D, D|q-1 and q^3|2^(q-1)-1.

Proof: C(X-1)=2^D-1. If q divides C and X-1, then C is p mod q;
q=p follows, impossible because any prime factor of 2^(p^k)-1
exceeds p (donor #7). Thus gcd(C,X-1)=1. FLT and the Mersenne
gcd identity show that any q|C has order D: gcd(D,q-1) divides
D and cannot divide p^k. In particular q>D. As q cannot divide n,
LTE transports square divisibility from the full Mersenne value
to 2^D-1, and coprimality transfers it to C. For a powerful
nonsquare integer some prime exponent is odd and at least three.
Ljunggren's classical square-repunit classification implies C
is nonsquare for p>2: the only positive-base solutions with
length >2 are (base,length)=(3,5),(7,4), neither with a power
of two base. For p=2, C=2^(2^k)+1 is 3 at k=0 and otherwise
one more than a square. Finally D|q-1 transfers the cube.

The Lean theorem layer_cubic_witness retains Nonsquare C as an
explicit premise; no Ljunggren proof is supplied or silently assumed.
Two- and three-adic layers have direct elementary Lean square gaps.
The general square-repunit result is a published mathematical donor,
not a verified Lean dependency.

## Uniform finiteness bridge

Suppose B>=2 bounds all cubic Wieferich primes. For any exceptional
n>1, let P be its largest prime factor. Use the layer with D=P to
force a cubic prime q>P, so P<=B. For every prime power D|n with
D>B, the support bound holds automatically and the layer theorem
forces q>D>B, a contradiction. Consequently every prime-power
divisor of n is <=B. Hence n divides B! (indeed lcm(1,...,B)).
Thus there are only finitely many exceptional n.

Contrapositive: infinite powerful Mersenne exponents imply
infinitely many cubic Wieferich primes, even with prime-power
multiplicative order of 2. This handles unbounded valuations on
fixed support, not just the prime-exponent lane. It does not
prove that the cubic primes are finite or settle Erdős #936.

References:
- Ljunggren 1943, square Nagell–Ljunggren equation; statement in
  https://www.academia.edu/88304022/Odd_Repdigits_to_Small_Bases_Are_Not_Perfect
- Classical square Mersenne factor / Wieferich link:
  https://t5k.org/notes/proofs/SquareMerDiv.html
- Certified largest-prime transport #7:
  dcefb903f314ccec755d4fa48289197e47dc90a2.

No priority claim. Exact-head Lean gate is separate from the
written argument and arithmetic fixtures. No registry action.

## Elementary replacement for Ljunggren on these dyadic layers

For every odd p=2m+1>=3 and k>=1 put X=2^(p^k), D=4^m, and
C=1+X+...+X^(2m). Then D|X and X>=2D. Define
c_i=binom(2i,i)/4^i, P=sum_{i=0}^m c_i X^(m-i).
The standard formal binomial identity (1-t)^(-1/2)^2=(1-t)^(-1)
gives sum_{i=0}^j c_i c_(j-i)=1. All c_i are positive, and c_m<1.

In P^2 the coefficients of X^(2m-j) equal 1 for j<=m; for
m<j<=2m they are in [0,1], since the convolution is truncated.
Therefore
  0 <= C-P^2 <= sum_{i=0}^{m-1} X^i < X^m/(X-1).
Also P>=X^m. Since D|X, all terms of P except the constant
c_m are integers. Write P=A+b/D with A an integer and
b=binom(2m,m), 0<b<D. Let S=D*P=D*A+b.
Because X-1>D, the error bound gives
  0 <= D^2*C-S^2 < D*X^m <= S < 2*S+1.
Thus S^2 <= D^2*C < (S+1)^2, while D*A<S<D*(A+1).
If C=y^2 then D*y is an integer between S and S+1, so D*y=S,
which is impossible because S has remainder b mod D.
This proves nonsquareness directly. For k=0, C=2^p-1 is 3 mod 4.
For p=2, the elementary square-gap proof in Lean handles all k.

This argument needs only the central-binomial convolution, finite sum
coefficient comparison, and dyadic divisibility. No deep Diophantine
theorem is required. The new Lean lemma scaled_square_gap is the
integer-only terminal step; the general coefficient and remainder
transport is still to be formalized. Mathlib's
Data.Nat.Choose.Central supplies centralBinom_lt_four_pow and
RingTheory.PowerSeries.Binomial supplies binomialSeries_add.
Independent exact-integer tests construct S and check the two gap
inequalities for every tested odd prime-power layer with k>=1.
