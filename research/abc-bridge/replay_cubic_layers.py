from math import isqrt, comb
from fractions import Fraction

def require(b):
    if not b:
        raise AssertionError("cubic layer replay failure")

primes=[p for p in range(2,4001) if all(p%d for d in range(2,isqrt(p)+1))]
layers=hits=0
for p in [p for p in primes if p <= 43]:
    for j in range(4):
        d=p**(j+1)
        a=p**j
        for q in primes:
            x=pow(2,a,q)
            g=0
            for _ in range(p):
                g=(1+x*g)%q
            if g==0:
                hits+=1
                require(pow(2,d,q)==1 and pow(2,a,q)!=1)
                require((q-1)%d==0 and q>d)
        if d<=100000:
            value=(2**d-1)//(2**a-1)
            require(value>1 and isqrt(value)**2!=value)
            layers+=1

# Independent coefficient-convolution proof replay, exact rational arithmetic.
c=[Fraction(comb(2*i,i),4**i) for i in range(81)]
for k in range(81):
    require(sum(c[i]*c[k-i] for i in range(k+1))==1)
    require(0<c[k]<=1)
    if k: require(c[k]<=Fraction(1,2))
for p in [p for p in primes if 3<=p<=43]:
    h=(p-1)//2
    x=2**p
    T=sum(c[i]*x**(h-i) for i in range(h+1))
    L=sum(x**i for i in range(p))
    u=T-c[h]
    require(u.denominator==1)
    require(u*u<L<(u+1)**2)
    require(0<=L-T*T<x**h*Fraction(1,x-1))

# Falsifier: using an arbitrary exponent rather than a prime-power
# primitive layer can retain old prime factors. Phi_6(2)=3, while
# 3 divides 2^2-1. In contrast the prime-power layers isolate primes.
require(2**2-2+1==3 and (2**2-1)%3==0)
require(2**3+1==9)
print(f"Replay: {layers} exact nonsquare layers, {hits} primitive prime hits, "
      "81 rational coefficient convolutions, boundary controls")
