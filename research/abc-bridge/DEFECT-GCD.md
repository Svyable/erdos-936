# Exact defect gcd

For integer prime weights w, put D(n)=sum_{p|n}(n/p)v_p(n)w(p), c=a+b,
W=aD(b)-bD(a), and delta=D(c)-D(a)-D(b).

For coprime a,b and c>0 let Q=c/product of active primes dividing c.
Then gcd(Q,|W|)=gcd(Q,|delta|). The same holds with the ordinary radical
cofactor. More generally any d dividing c and D(c) has the identical
divisibility obstruction, for each divisor of d.

Proof: W=cD(b)-bD(c)+b delta. Modulo d the first two terms vanish.
Since gcd(d,b)=1, each divisor e|d divides W iff it divides delta.
Taking e equal to either gcd gives equality. The active cofactor divides
D(c) by the independently checked donor in PR #5 at
06af067d8deffe71e1bef8c9ac2ff1ea4e4bf50c.

Controls at 1+24=25:
- all weights 1: W=44, delta=-34, Q=5; divisibility fails.
- weight at 3 set to 3, all others 1: W=60, delta=-50, Q=5;
  divisibility holds despite nonzero delta.
- all weights zero: Q=25, both sides zero.

This is an unconditional finite theorem, not a uniform size bound on W
or a resolution of ABC or #936. No historical novelty claim. The source
uses Pasten's weighted derivative via the same-repository donor. The
remaining analytic wall is to construct small nonzero W with delta
divisible by Q uniformly, not to impose extra exact additivities.
Dedicated CI checks the donor and this module with fatal warnings twice,
and audits seven named transitive axiom lists.
