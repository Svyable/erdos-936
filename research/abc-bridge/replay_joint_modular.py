#!/usr/bin/env python3
"""Independent arithmetic tests of the joint period and support monotonicity."""
from math import gcd,prod
from pathlib import Path
import random,re,sys

def need(b,msg):
    if not b: raise RuntimeError(msg)

def factors(n):
    a={}
    p=2
    while p*p<=n:
        while n%p==0:
            a[p]=a.get(p,0)+1
            n//=p
        p+=1
    if n>1:a[n]=1
    return a

def D(n,w):
    return sum(n//p*e*w.get(p,0) for p,e in factors(n).items())

def Q(m,w):
    return m//prod(p for p in factors(m) if w.get(p,0)!=0)

def period(n,w):
    P=Q(2**n-1,w)*Q(2**n+1,w)
    return P//gcd(P,n)

def compatible(n,w):
    N=2**n
    return all((D(m,w)-D(N,w))%Q(m,w)==0 for m in (N-1,N+1))

rng=random.Random(936)
count=0
for n in range(1,25):
    ps=set(factors(2**n-1))|set(factors(2**n+1))
    for _ in range(40):
        w={p:rng.randrange(-3,4) for p in ps}
        K=period(n,w)
        need(K>0,"positive period")
        for x in (0,1,-1,K,-K,2*K,K+1,rng.randrange(-100,101)):
            v=dict(w);v[2]=x
            need(period(n,v)==K,"weight at 2 invariance")
            need(compatible(n,v)==(x%K==0),(n,w,K,x))
            count+=1
        v={p:x for p,x in w.items() if rng.randrange(2)}
        need(period(n,v)%K==0,"support monotonicity")
        count+=1
w={2:65}
need(Q(63,w)==63 and Q(65,w)==65 and period(6,w)==1365,"joint period")
need((D(65,w)-D(64,w))%65==0 and not compatible(6,w),"maximum falsifier")
print("PASS",count,"joint congruence and monotonicity checks plus max falsifier")
if len(sys.argv)>1:
    rows=re.findall(r"^'Erdos936\.JointModular\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
    names={"residual_defect_bridge","power_residual_iff","weight_period_iff","joint_compatibility_iff","period_eq_of_odd_agree","least_nonzero_weight","weight_period_mono","joint_period_support_mono","product_not_max_control"}
    need(len(rows)==len(names) and {n for n,_ in rows}==names,"wrong named audit set")
    for n,ax in rows:
        need({a.strip() for a in ax.split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},n)
    print("PASS nine standard-axiom reports")
