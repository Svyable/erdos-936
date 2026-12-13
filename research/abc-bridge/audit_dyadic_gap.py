#!/usr/bin/env python3
"""Exact coefficient and integer-gap regression controls; proof comes from Lean."""
import re,sys
from fractions import Fraction
from math import comb,isqrt
from pathlib import Path

def require(b,label):
    if not b: raise RuntimeError(label)
def c(n):
    return Fraction(comb(2*n,n),4**n)
for n in range(101):
    require(sum(c(i)*c(n-i) for i in range(n+1))==1,("convolution",n))
cases=0
for m in range(1,26):
    D=4**m
    for X in (2*D,3*D,7*D,32*D):
        C=sum(X**i for i in range(2*m+1))
        S=sum(comb(2*i,i)*4**(m-i)*X**(m-i) for i in range(m+1))
        require(0<S%D<D and S%D==comb(2*m,m),("remainder",m,X))
        require(S*S<=D*D*C<(S+1)**2,("gap",m,X))
        require(isqrt(C)**2!=C,("nonsquare",m,X))
        cases+=1
require(sum(3**i for i in range(5))==11**2,"base condition boundary")
require(sum(7**i for i in range(4))==20**2,"even length boundary")
print("PASS 101 exact convolutions,",cases,"large-base square gaps, and two boundary controls")
if len(sys.argv)>1:
    names={"c_recurrence","choose_neg_half","choose_neg_one","convolution","truncated_square_coeff","root_sum","root_error_bounds","root_ge_leading","cast_scaledRoot","scaledRoot_remainder","integer_gap","repunit_nonsquare","odd_length_base_two","odd_length_dyadic","two_prime_layer","prime_layer_nonsquare"}
    allowed={"propext","Classical.choice","Quot.sound"}
    rows=re.findall(r"^'Erdos936\.DyadicSquareGap\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
    require(len(rows)==len(names) and {n for n,_ in rows}==names,"named audit set")
    for n,ax in rows:
        require({a.strip() for a in ax.split(",") if a.strip()}<=allowed,n)
    for f in ("DyadicSquareGap","DyadicRepunit","DyadicPrimeLayer"):
        require(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|(?m:^\s*axiom\s)",Path(f+".lean").read_text()),f)
    print("PASS 16 exact transitive standard-axiom reports")
