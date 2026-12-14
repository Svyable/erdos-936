#!/usr/bin/env python3
"""Independent exact layer checks, not a search for powerful Mersenne exponents."""
import re,sys
from pathlib import Path
from math import prod

def require(b,label):
    if not b:
        raise RuntimeError(label)

def factors(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p+=1 if p==2 else 2
    if n>1:
        out[n]=out.get(n,0)+1
    return out

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def order(q,d):
    return next(j for j in divisors(d) if pow(2,j,q)==1)

C={}
seen={}
checks=0
for d in range(1,49):
    M=(1<<d)-1
    den=prod(C[e] for e in divisors(d) if e<d)
    C[d],r=divmod(M,den)
    require(r==0,("cyclotomic factorization",d))
    if d==1:
        continue
    require(C[d]>1,("nonunit",d))
    for q,e in factors(C[d]).items():
        j=factors(d).get(q,0)
        o=order(q,d)
        require(d==q**j*o,("exact slot",d,q,j,o))
        require(o>1 and (q-1)%o==0,("eligible order",d,q,o))
        require((q,j) not in seen,("slot collision",d,q,j))
        require(any(p<q for p in factors(o)),("smaller prime",d,q,o))
        seen[q,j]=d
        checks+=1

# The older two-slot capacity fails at mixed, nonsquarefree indices.
# q=3 has order 2; its three slots at 2,6,18 all occur.
require(C[2]==C[6]==3 and C[18]==57 and C[18]%3==0,"three-slot boundary")
require(seen[3,0]==2 and seen[3,1]==6 and seen[3,2]==18,"exact three slots")

# Verify the combinatorial demand formula independently.
for n in range(2,1001):
    fs=factors(n)
    require(len(divisors(n))==prod(e+1 for e in fs.values()),("divisor cardinality",n))
    a=min(fs)
    require(sum(e+1 for p,e in fs.items() if p!=a)==sum(fs.values())+len(fs)-fs[a]-1,
            ("internal capacity",n))

print("PASS",checks,"exact order/slot checks, 999 divisor and capacity controls, three-slot boundary")
if len(sys.argv)>1:
    names={"C_gt_one","full_order_factorization","full_slot_unique","order_divides_index","requires_smaller_prime","external_wieferich","full_packing","full_divisor_count","least_not_eligible","divisor_count_excluding_least"}
    rows=re.findall(r"^'Erdos936\.FullDivisorPacking\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
    require(len(rows)==len(names) and {n for n,_ in rows}==names,"exact named report set")
    for n,ax in rows:
        require({a.strip() for a in ax.split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},n)
    for f in ("AbcBridge","LargestPrimeDescent","DyadicSquareGap","DyadicRepunit","DyadicPrimeLayer","CyclotomicCubic","CyclotomicCubicComplete","CubicPacking","CompositePacking","FullDivisorPacking"):
        require(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|(?m:^\s*axiom\s)",Path(f+".lean").read_text()),f)
    print("PASS 10 exact standard-axiom reports and complete source guard")
