"""Exact integer replay of the sparse arithmetic-derivative obstructions."""
from itertools import combinations
from math import factorial, gcd, prod


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def derivative(n, weights):
    return sum(n // p * e * weights.get(p, 0) for p, e in factors(n).items())


def check(ok, case):
    if not ok:
        raise AssertionError(case)


def run():
    powers = [2**n for n in range(2, 25)]
    factorials = [factorial(n) for n in range(2, 13)]
    adjacent = singles = subsets = 0
    for N in powers + factorials:
        pf = factors(N)
        D = N // prod(pf)
        G = gcd(*(N // p * e for p, e in pf.items()))
        for M in (N - 1, N + 1):
            mf = factors(M)
            if not mf:
                continue
            adjacent += 1
            check(gcd(N, M) == 1, (N, M))
            for q, e in mf.items():
                a = M // q * e
                least = G // gcd(a, G)
                check(D <= e * least, (N, M, q))
                singles += 1
            if N not in powers:
                continue
            n = pf[2]
            for k in range(1, len(mf) + 1):
                for Q in combinations(mf, k):
                    E = M // prod(Q)
                    L = gcd(*(M // q * mf[q] for q in Q))
                    K = N // 2 * n
                    least = L // gcd(L, K)
                    check((n * least) % E == 0, (N, M, Q))
                    subsets += 1

    check(derivative(16, {2: 1, 3: 4, 5: 4}) == 32, "positive control: N")
    check(derivative(15, {2: 1, 3: 4, 5: 4}) == 32, "positive control: M")
    check(32 * 5 == derivative(15, {3: 32}), "one-prime boundary")
    check(derivative(1, {2: 1}) == 0, "empty prime support")
    print(f"PASS: {adjacent} adjacent cases, {singles} single-prime cases, {subsets} subsets")


if __name__ == "__main__":
    run()
