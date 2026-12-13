"""Independent exact-integer checks of the local and closure identities."""
from math import lcm

def require(condition):
    if not condition:
        raise AssertionError('closure replay check failed')

def prime_factors(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append(n)
    return out

def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def step(n):
    return lcm(n, *(q for q in prime_factors(2**n - 1)
                   if pow(2, q-1, q*q) != 1))

primes = [q for q in range(3, 1000, 2) if prime_factors(q) == [q]]
checks = hits = 0
for n in range(1, 181):
    for q in primes:
        for sign in (-1, 1):
            value = 2**n + sign
            if value % q == 0:
                hits += 1
                require(valuation(value,q) == valuation(2**(q-1)-1,q) + valuation(n,q))
                require((value % (q*q) == 0) == (n % q == 0 or pow(2,q-1,q*q) == 1))
            checks += 1
steps = {n:step(n) for n in range(1, 41)}
monotone = 0
for d in steps:
    N = 2**d-1
    require(steps[d] % d == 0)
    require((steps[d] == d) == all(N % (p*p) == 0 for p in prime_factors(N)))
    for n in steps:
        if n % d == 0:
            require(steps[n] % steps[d] == 0)
            monotone += 1
require(steps[1] == 1 and steps[2] == 6 and steps[3] == 21)
require(steps[6] == 42)
require(steps[7] == 889)
# Independent Lucas-Lehmer recurrence, not a primality assumption.
M = 2**127-1
s = 4
for _ in range(125):
    s = (s*s - 2) % M
require(s == 0)
require(2**3-1 == 7 and 2**7-1 == 127)
require(2**3+1 == 9)
# Ordinary divisor closure fails: 3 is simple at exponent 2, squared at 6.
require(valuation(2**2-1,3) == 1 and valuation(2**6-1,3) == 2)
print(f"Independent replay: {checks} signed prime/exponent checks, {hits} divisor hits, "
      f"{len(steps)} exact closure steps, {monotone} divisibility comparisons, M127 residue zero")
