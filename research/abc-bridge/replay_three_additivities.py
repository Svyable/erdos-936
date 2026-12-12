"""An exact replay of the prime support, residue, and two-test boundary."""
import re
import sys
from math import gcd
from pathlib import Path

from replay_sparse_derivative import check, derivative


def run():
    checks = 0
    for a in range(1, 91):
        for b in range(1, 91):
            if gcd(a, b) != 1:
                continue
            c = a + b
            for j in (2, 4, 6):
                s = a**j + c**j
                even = b % 2 == 0
                check(s % 4 == (2 if even else 1), (a, b, j, "mod four"))
                check(gcd(s, a*b*c) == (2 if even else 1), (a, b, j, "support"))
                if even:
                    x, y = a*a, c*c
                    check((4*x*y-x*x-y*y) % 8 == 2, (a, b, j, "determinant"))
                checks += 1
    w = {2: 21120, 3: -76904, 5: 110363, 11: 19915}
    check(derivative(5,w) + derivative(6,w) == derivative(11,w), "original additivity")
    for j, expected in ((2,0), (4,0), (6,2440606080)):
        check(derivative(5**j,w) + derivative(11**j,w) -
              derivative(5**j + 11**j,w) == expected, ("residual", j))
    check(5*derivative(11,w) - 11*derivative(5,w) == -1114418, "nonzero W")
    print(f"PASS: {checks} coprime power sums; exact two-test boundary")


def audit(report):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in (
        "deriv_pow_mul", "common_prime_power_sum", "deriv_even_power_sum",
        "three_additivities_force_zero", "three_additivities_kill_wronskian",
        "two_additivities_boundary",
    ):
        decl = f"'Erdos936.SparseDerivative.{name}'"
        m = re.search(re.escape(decl) + r" depends on axioms: \[([^]]*)\]", report)
        if m:
            check(set(filter(None, map(str.strip, m[1].split(",")))) <= allowed, decl)
        else:
            check(decl + " does not depend on any axioms" in report, decl)
    print("PASS: six named standard-axiom audits")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        audit(Path(sys.argv[1]).read_text())
    run()
