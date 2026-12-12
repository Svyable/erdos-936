"""Independent modular checks, not a proof of the universal theorem."""
from math import isqrt

def primes(n):
    return [p for p in range(2, n+1) if all(p % q for q in range(2, isqrt(p)+1))]

def valuation(p, x):
    assert x > 0
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k

ps = primes(1000)
order_controls = transfer_controls = descent_controls = 0
for q in ps[:15]:
    m = q
    while m <= 500:
        for p in ps:
            order_controls += 1
            if pow(2,m,p) == 1:
                assert p > q
                for l in range(1,31):
                    if l % p:
                        assert valuation(p,(1 << (m*l))-1) == valuation(p,(1 << m)-1)
                        transfer_controls += 1
        m *= q

for n in range(2,1001):
    q = max(p for p in ps if n % p == 0)
    m = q
    while n % (m*q) == 0:
        m *= q
    for p in ps:
        if pow(2,m,p) == 1 and pow(2,m,p*p) != 1:
            assert pow(2,n,p) == 1 and pow(2,n,p*p) != 1
            descent_controls += 1

assert valuation(3,2**2-1) == 1 and valuation(3,2**6-1) == 2
print(f"order controls={order_controls}; transfer controls={transfer_controls}; descent witnesses={descent_controls}")
