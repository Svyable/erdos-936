#!/usr/bin/env python3
"""Finite independent checks of exact layer structure, not evidence of exceptions."""
import re,sys
from pathlib import Path
from math import prod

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
    if n>1:out[n]=out.get(n,0)+1
    return out
def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
def good(d):
    f=factors(d)
    return d>1 and (len(f)==1 or all(e==1 for e in f.values()))
def order(q):
    a=2%q
    k=1
    while a!=1:
        a=a*2%q
        k+=1
        need(k<q,("order",q))
    return k
C={}
slots={}
modchecks=slotchecks=familychecks=0
for d in range(1,37):
    denominator=prod(C[e] for e in divisors(d) if e<d)
    C[d],rem=divmod((1<<d)-1,denominator)
    need(rem==0,("cyclotomic",d))
    if d>1 and all(e==1 for e in factors(d).values()):
        need(C[d]%4==3,("residue",d))
        modchecks+=1
    if not good(d):continue
    for q,e in factors(C[d]).items():
        # Compute order from the divisors of d; no linear walk over q.
        o=next(j for j in divisors(d) if pow(2,j,q)==1)
        slot=(q,d%q==0)
        need(d==o if d%q else d==q*o,("slot",d,q,o))
        need(slot not in slots,("duplicate slot",d,q,slots.get(slot)))
        slots[slot]=d
        need(d<=q*(q-1),("capacity",d,q))
        slotchecks+=1
for n in range(2,501):
    fs=factors(n)
    count=sum(good(d) for d in divisors(n))
    need(count==2**len(fs)-1+sum(e-1 for e in fs.values()),("family cardinal",n,count))
    familychecks+=1
need(C[2]==3 and C[6]==3,"internal prime 3 occupies two different slots")
print("PASS",modchecks,"squarefree mod-4 checks,",slotchecks,"slot checks,",familychecks,"family cardinal controls")
if len(sys.argv)>1:
    names=set(["C_prod","squarefree_C_mod_four","squarefree_C_nonsquare","primitive_order","imprimitive_squarefree_order","squarefree_slot_unique","external_square","nonsquare_internal_or_cube","squarefree_internal_or_cube","C_prime_power","good_nonsquare","good_imprimitive_squarefree","good_slot_unique","internal_requires_smaller","external_cube_wieferich","externalGood_wieferich","internal_index_capacity","large_index_forces_large_cube","combined_packing","squarefree_packing","combined_support_bound","exponential_support_bound"])
    rows=re.findall(r"^'Erdos936\.CompositePacking\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
    need(len(rows)==len(names) and {n for n,_ in rows}==names,"exact named audit set")
    for n,ax in rows:
        need({a.strip() for a in ax.split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},n)
    for f in ("AbcBridge","LargestPrimeDescent","DyadicSquareGap","DyadicRepunit","DyadicPrimeLayer","CyclotomicCubic","CyclotomicCubicComplete","CubicPacking","CompositePacking"):
        need(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|(?m:^\s*axiom\s)",Path(f+".lean").read_text()),f)
    print("PASS 22 exact standard-axiom reports and source guard")
