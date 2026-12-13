# Joint modular period for Erdős #936

Written theorem, Lean candidate until the exact-head gate passes. This is a
structural congruence result, not a solution of the eventual conjecture.

Fix n>0, N=2^n, M_-=N-1 and M_+=N+1. For a fixed odd prime-weight
assignment w let Q_±=M_±/product of the active prime divisors of M_±.
Use the weighted arithmetic derivative from #5 and the defect identity
from #8. Demand both Q_± divide D_w(M_±)-D_w(N); the two residuals
are the corresponding ABC defects up to sign.

Then the simultaneous condition is exactly

  K | |w(2)|,  K = Q_- Q_+ / gcd(Q_- Q_+, n).

In particular the least nonzero magnitude of w(2) is K, attained by
setting w(2)=K while leaving all odd coordinates unchanged. Deleting
active odd prime coordinates cannot decrease K, and the original period
divides the new period.

Proof: Q_± divides D_w(M_±) by the active-cofactor lemma. Hence modular
compatibility is equivalent to Q_± dividing D_w(N)=n*2^(n-1)*w(2).
Coprimality cancels the power of 2. The two odd neighbors are coprime
(their difference is 2), hence so are the cofactors. Their simultaneous
divisibility is equivalent to Q_- Q_+ dividing n*w(2). Cancel the gcd
of n and the product to obtain the exact period. Odd support does not
change when w(2) changes, so attainment is constructive. Removing
active odd primes increases the cofactors in the divisibility order;
the scalar period is monotone in that order.

Boundary: n=6, all odd weights zero, gives cofactors 63 and 65. The
individual periods are 21 and 65; their maximum, 65, satisfies only
the plus congruence, while the simultaneous period is 1365. Both
signs are genuinely paid for by the same coordinate. No uniform bound
on the unrestricted #936 sequence follows. Requiring both signs
is stronger than the separate problems; do not transport a joint
obstruction into a single-sign theorem without its hypotheses.

Prior art: Pasten https://arxiv.org/abs/2106.16165; Laniewski–Müller
https://arxiv.org/abs/2610.26490 determine the exact-additivity Wronskian
image. Zeng https://hexagonmath.org/2610.00630v1 studies modular
derivative lattices. This packet concerns the two-sign active-support
period and a precise optimization/monotonicity statement, not ownership
of those classical or published ingredients. Priority not established.

Donor #8 pinned at 381434c9553e3f85bfa8cb12ccb4f907d279fa56.
No upstream or registry action. CI independently compiles all three
modules and checks nine named transitive axiom reports.
