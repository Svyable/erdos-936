#!/usr/bin/env python3
"""Exact named audits and finite checks of the layer/order mechanism.

The finite checks are independent regression controls, NOT checks on
hypothetical nontrivial powerful Mersenne exponents.
"""
import re,sys
from pathlib import Path
from math import isqrt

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
    if n>1: out[n]=out.get(n,0)+1
    return out

def order2(q):
    r=2%q
    d=1
    while r!=1:
        r=r*2%q
        d+=1
        require(d<q,("order",q))
    return d

# Test exact factorization and pairwise-disjointness on all prime powers <= 36.
layers={}
checks=0
for d in range(2,37):
    fs=factors(d)
    if len(fs)!=1: continue
    p,j=next(iter(fs.items()))
    old=(1<<(p**(j-1)))-1
    M=(1<<d)-1
    L=M//old
    require(M==old*L,("layer",d))
    require(isqrt(L)**2!=L,("square",d))
    for q,e in factors(L).items():
        require(q>d and (q-1)%d==0,("order divisor",d,q))
        # Avoid a linear order loop for large primes: since d=p^j
        # and pow(2,d/p,q)!=1, the order is exactly d.
        require(pow(2,d,q)==1 and pow(2,d//p,q)!=1,("exact order",d,q))
        require(q not in layers,("duplicate layer",d,q,layers.get(q)))
        require(M%(q**e)==0 and M%(q**(e+1))!=0,("valuation",d,q))
        layers[q]=d
        checks+=1
# Boundary: internal simple prime witnesses can exist without cubes.
require(3 in factors((1<<6)-1) and 6%3==0,"internal control")
require(layers[3]==2 and layers[7]==3,"different orders")
print("PASS",checks,"exact layer-factor/order/valuation checks; internal witness boundary")

if len(sys.argv)>1:
    names={"layer_order_dvd_exponent","common_layer_prime_unique","external_layer_square","layer_internal_or_cube","layerIndices_card","threshold_packing","tail_packing","global_cubic_count","largest_prime_ray_count","excess_multiplicity_bound","each_valuation_le_external_count","repeated_exponent_prime_forces_two"}
    allowed={"propext","Classical.choice","Quot.sound"}
    rows=re.findall(r"^'Erdos936\.CubicPacking\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
    require(len(rows)==len(names) and {n for n,_ in rows}==names,"exact named audit set")
    for n,ax in rows:
        require({a.strip() for a in ax.split(",") if a.strip()}<=allowed,n)
    for f in ("AbcBridge","LargestPrimeDescent","DyadicSquareGap","DyadicRepunit","DyadicPrimeLayer","CyclotomicCubic","CyclotomicCubicComplete","CubicPacking"):
        require(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|(?m:^\s*axiom\s)",Path(f+".lean").read_text()),f)
    print("PASS 12 exact transitive standard-axiom reports; complete source guard")
