# Dyadic repunit nonsquareness — formal proof packet

This packet targets the missing all-prime nonsquare premise in #15 and
#16, independently of their number-theoretic modules. No deep
Diophantine classification or conjectural input is imported.

Theorem: for natural m>0 and X with 4^m | X and X>4^m+1, the
odd repunit C=sum_{i=0}^{2m} X^i is not a square.
The more specialized prime_layer_nonsquare theorem states that
sum_{i=0}^{p-1} (2^(p^k))^i is nonsquare for every prime p and k>=0.

Proof:
1. c_i=centralBinom(i)/4^i in Q. Mathlib's central-binomial recurrence
   and generalized binomial Vandermonde identity give
   sum_{i+j=n} c_i*c_j=1.
2. The first m+1 coefficients truncated as a polynomial have square
   coefficients in [0,1], exactly 1 through degree m.
3. P=X^m*T_m(1/X). Evaluation and coefficient comparison give
   0<=C-P^2<=sum_{i<m} X^i and X^m<=P.
4. S=4^m P is integral, and S=4^m A+centralBinom(m), with the
   remainder strictly between zero and 4^m.
5. D=4^m<X-1 gives D*(C-P^2)<P, whence
   S^2<=D^2 C<(S+1)^2. A square C would imply D*y=S, contradicting
   the nonzero remainder. All comparisons use exact rational or
   natural arithmetic.
6. For odd p=2m+1 and k>=1, p^k>=2m+1, so X=2^(p^k) meets both
   hypotheses. For k=0, the Mersenne value is 3 mod 4. The p=2
   layers are elementary square gaps.

This is an elementary specialized proof, not a novelty claim for
classical square-repunit classification. Mathlib donors: 
Mathlib.Data.Nat.Choose.Central, RingTheory.Binomial,
RingTheory.PowerSeries.Trunc and polynomial evaluation.

Independent controls include C=121 at base 3, length 5, showing
the large-base condition cannot simply be dropped, and C=400 at
base 7 length 4. The theorem itself is universal.

The first two modules passed a separate local Lean 4.36.0 replay
at Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, exit 0,
12 named standard-axiom reports. The full packet requires its
own exact pinned repository CI; local diagnostics are not a
substitute for that gate. No full #936 solution is claimed.
