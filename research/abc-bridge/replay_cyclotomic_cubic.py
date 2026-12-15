#!/usr/bin/env python3
"""Independent arithmetic fixtures; not a substitute for the kernel."""
from math import gcd,isqrt,comb
from pathlib import Path
import re,sys

def require(ok,what):
    if not ok: raise RuntimeError(what)

def primes(limit):
    s=bytearray(b"\x01")*(limit+1)
    s[:2]=b"\x00\x00"
    for p in range(2,isqrt(limit)+1):
        if s[p]: s[p*p::p]=b"\x00"*((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if s[p]]

def layer(p,k):
    a=2**(p**k)
    return sum(a**j for j in range(p))

ps=primes(10000)
layers=hits=gaps=0
for p in ps[:15]:
    k=0
    while p**(k+1)<=10000:
        x=2**(p**k)-1
        z=layer(p,k)
        d=p**(k+1)
        require(z*x==2**d-1,(p,k,"factorization"))
        require(gcd(x,z)==1,(p,k,"coprime"))
        require(isqrt(z)**2!=z,(p,k,"square"))
        if p>2 and k>0:
            m=(p-1)//2
            D=4**m
            X=x+1
            S=sum(comb(2*i,i)*4**(m-i)*X**(m-i) for i in range(m+1))
            A,c=divmod(S,D)
            require(0<c<D and c==comb(2*m,m),"dyadic remainder")
            require((D*A)<S<D*(A+1),"fractional square root")
            require(S*S<=D*D*z<(S+1)**2,"scaled square gap")
            gaps+=1
        for q in ps:
            if z%q==0:
                require((q-1)%d==0 and q>d and x%q!=0,(p,k,q))
                hits+=1
        layers+=1
        k+=1
require(layer(2,0)==3 and layer(3,0)==7 and layer(3,1)==73,"boundary layers")
print("PASS",layers,"prime-power layers,",hits,"prime factor/order checks,",gaps,"scaled square-gap certificates")
if len(sys.argv)>1:
    expected={"layer_mul_old","layer_prime_not_old","layer_coprime_old","layer_order_dvd_pred","layer_prime_gt_order","powerful_nonsquare_cube","layer_powerful_of_support_bound","layer_cubic_witness","scaled_square_gap","two_layer_nonsquare","three_layer_nonsquare","exponent_dvd_factorial_of_bounded_cubic"}
    text=Path(sys.argv[1]).read_text()
    rows=re.findall(r"^'Erdos936\.CyclotomicCubic\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M)
    require(len(rows)==len(expected) and {n for n,_ in rows}==expected,"missing declarations")
    for n,ax in rows:
        require({a.strip() for a in ax.split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},n)
    for file in ("AbcBridge","LargestPrimeDescent","CyclotomicCubic"):
        require(not re.search(r"\b(sorry|admit|native_decide)\b|(?m:^\s*axiom\s)",Path(file+".lean").read_text()),file)
    print("PASS twelve exact standard-axiom reports")
