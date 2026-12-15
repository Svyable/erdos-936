#!/usr/bin/env python3
"""Independent integer controls plus exact named transitive-axiom gate."""
import math
import random
import re
import sys
from pathlib import Path

def require(ok, label):
    if not ok:
        raise RuntimeError(label)

def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out

def D(n, w):
    return sum(n//p * e * w(p) for p,e in factors(n).items())

def check(a,b,w):
    c=a+b
    W=a*D(b,w)-b*D(a,w)
    delta=D(c,w)-D(a,w)-D(b,w)
    Q=c//math.prod(p for p in factors(c) if w(p)!=0)
    require(D(c,w)%Q==0, "active cofactor")
    require(math.gcd(Q,W)==math.gcd(Q,delta), (a,b,Q,W,delta))
    R=c//math.prod(factors(c))
    require(math.gcd(R,W)==math.gcd(R,delta), "radical cofactor")
    return W,delta,Q

require(check(1,24,lambda p:1)==(44,-34,5), "falsifier")
require(check(1,24,lambda p:3 if p==3 else 1)==(60,-50,5), "nonzero defect")
require(check(1,24,lambda p:0)==(0,0,25), "zero weights")
rng=random.Random(936)
count=0
for a in range(1,81):
    for b in range(1,81):
        if math.gcd(a,b)!=1:
            continue
        w={p:rng.randrange(-4,5) for p in factors(a*b*(a+b))}
        for f in (lambda p:1,lambda p:w.get(p,0),lambda p:0):
            check(a,b,f)
            count+=1
print("PASS",count,"coprime weighted triples and 3 boundary controls")

if len(sys.argv)>1:
    rows=re.findall(r"^'Erdos936\.DefectGcd\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
    expected={"wronskian_defect_identity","divisor_iff","cofactor_gcd_eq","active_cofactor_gcd_eq","radical_cofactor_gcd_eq","ordinary_defect_falsifier","nonzero_defect_control"}
    allowed={"propext","Classical.choice","Quot.sound"}
    require(len(rows)==len(expected) and {x for x,_ in rows}==expected,"missing or extra declarations")
    for name,axioms in rows:
        require({a.strip() for a in axioms.split(",") if a.strip()}<=allowed,name)
    print("PASS seven exact transitive axiom reports")
