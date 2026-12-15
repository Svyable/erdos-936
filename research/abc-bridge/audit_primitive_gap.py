#!/usr/bin/env python3
"""Independent integer controls, not a search for nontrivial powerful Mersennes."""
from math import prod
from pathlib import Path
import re,sys

def need(b,label):
    if not b: raise RuntimeError(label)

def factors(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p+=1 if p==2 else 2
    if n>1: out[n]=out.get(n,0)+1
    return out

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def totient(n):
    v=n
    for p in factors(n): v=v//p*(p-1)
    return v

C={}
prims=imprims=norms=0
for d in range(1,49):
    C[d],rem=divmod((1<<d)-1,prod(C[e] for e in divisors(d) if e<d))
    need(rem==0,("factorization",d))
    if d==1: continue
    fs=factors(C[d])
    primitive=[q for q in fs if d%q!=0]
    need(bool(primitive)==(d!=6),("Bang-Zsigmondy boundary",d))
    for q,e in fs.items():
        if d%q==0:
            need(e==1 and q==max(factors(d)),("imprimitive",d,q,e))
            imprims+=1
        else:
            need(pow(2,d,q)==1 and all(pow(2,j,q)!=1 for j in divisors(d) if j<d),
                 ("primitive order",d,q))
            prims+=1
    if len(factors(d))>1:
        need(3**totient(d)<=C[d]**2,("norm lower",d))
        norms+=1
need(C[6]==3 and C[18]==57,"exception and mixed-index control")
for n in range(2,1001):
    k=len(factors(n))
    need(len(divisors(n))-k-int(n%6==0)>=1,("positive demand",n))
print("PASS",prims,"primitive factors,",imprims,"simple imprimitive factors,",norms,
      "norm bounds, 999 demand controls")
if len(sys.argv)>1:
    names={"layer_mul_proper_dvd","imprimitive_largest","imprimitive_not_square",
      "nonprimitive_layer_is_prime","primitive_packing","high_primitive_external",
      "divisor_count_primitive","norm_lower_nonprimepower","base_two_primitive",
      "divisor_count_primitive_unconditional","high_divisor_external_unconditional",
      "exceptional_full_order","exceptional_order_injection","unbounded_full_order_of_not_eventual"}
    rows=re.findall(r"^'Erdos936\.PrimitiveGap\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        Path(sys.argv[1]).read_text(),re.M)
    need(len(rows)==len(names) and {n for n,_ in rows}==names,"exact named declarations")
    for n,ax in rows:
        need({a.strip() for a in ax.split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},n)
    for f in ("AbcBridge","LargestPrimeDescent","DyadicSquareGap","DyadicRepunit","DyadicPrimeLayer",
              "CyclotomicCubic","CyclotomicCubicComplete","CubicPacking","CompositePacking",
              "FullDivisorPacking","PrimitiveGap","BangBaseTwo"):
        need(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|(?m:^\s*axiom\s)",
                           Path(f+".lean").read_text()),f)
    print("PASS 14 exact transitive standard-axiom reports and full source guard")
