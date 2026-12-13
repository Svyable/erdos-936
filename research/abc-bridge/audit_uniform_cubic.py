#!/usr/bin/env python3
"""Exact named audits of the repaired donor and final witness/reduction."""
from pathlib import Path
import re,sys

def require(b,m):
    if not b: raise RuntimeError(m)
names={"layer_mul_old","layer_prime_not_old","layer_coprime_old","layer_order_dvd_pred","layer_prime_gt_order","powerful_nonsquare_cube","layer_powerful_of_support_bound","layer_cubic_witness","scaled_square_gap","two_layer_nonsquare","three_layer_nonsquare","exponent_dvd_factorial_of_bounded_cubic","all_layer_nonsquare","unconditional_layer_cubic_witness","exceptional_dvd_factorial_of_bounded_layer_cubic","eventual_of_bounded_layer_cubic","unbounded_layer_cubic_of_not_eventually"}
rows=re.findall(r"^'Erdos936\.CyclotomicCubic\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",Path(sys.argv[1]).read_text(),re.M)
require(len(rows)==len(names) and {n for n,_ in rows}==names,"exact named audit set")
allowed={"propext","Classical.choice","Quot.sound"}
for n,ax in rows:
    require({a.strip() for a in ax.split(",") if a.strip()}<=allowed,n)
for f in ("AbcBridge","LargestPrimeDescent","DyadicSquareGap","DyadicRepunit","DyadicPrimeLayer","CyclotomicCubic","CyclotomicCubicComplete"):
    require(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|(?m:^\s*axiom\s)",Path(f+".lean").read_text()),f)
print("PASS 17 named cyclotomic reports plus source guard; 16 dyadic reports checked separately")
