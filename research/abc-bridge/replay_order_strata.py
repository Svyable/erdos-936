"""Exact finite controls for the order-stratum reverse bridge."""
from math import isqrt, prod

def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1

def prime(p):
    return all(p % d for d in range(2, isqrt(p) + 1))

primes = [p for p in range(3, 1101, 2) if prime(p)]
total = plus_hits = 0
orders = {}
for p in primes:
    pp = p * p
    order = next(d for d in range(1, p) if pow(2, d, p) == 1)
    orders[p] = order
    wieferich = pow(2, p - 1, pp) == 1
    for n in range(1, 1601):
        r = pow(2, n, pp)
        if r % p == p - 1:
            assert v2(order) == v2(n) + 1
            assert (r != pp - 1) == (not wieferich and n % p != 0)
            plus_hits += 1
        total += 1
for j in range(10):
    selected = [p for p in primes if any(pow(2, (2 ** j) * k, p) == p - 1
                                          for k in range(1, p, 2))]
    for size in range(5):
        n = (2 ** j) * 13 * prod(p * (orders[p] >> (j + 1)) for p in selected[:size])
        assert v2(n) == j
        assert all(pow(2, n, p * p) == p * p - 1 for p in selected[:size])
assert (total, plus_hits) == (292800, 3494)
print(f"{total:,} prime/exponent controls, {plus_hits:,} plus hits and 50 forcing fixtures passed.")
