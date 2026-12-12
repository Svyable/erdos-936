"""Fail closed unless the named Lean axioms are exactly within the allow-list."""
import re
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = (
    "activeCofactor_dvd_deriv", "radicalCofactor_dvd_deriv",
    "single_active_weight_floor", "activeCofactor_dvd_power_weight",
    "power_active_product_floor", "adjacent_single_active_weight_floor",
    "power_single_active_weight_floor", "factorial_single_active_weight_floor",
)
for name in names:
    decl = f"'Erdos936.SparseDerivative.{name}'"
    match = re.search(re.escape(decl) + r" depends on axioms: \[([^]]*)\]", report)
    if match:
        axioms = set(filter(None, map(str.strip, match[1].split(","))))
        if not axioms <= allowed:
            raise SystemExit(f"{decl}: unexpected axioms {axioms - allowed}")
    elif decl + " does not depend on any axioms" not in report:
        raise SystemExit(f"{decl}: no audit output")
print(f"PASS: {len(names)} named standard-axiom audits")
