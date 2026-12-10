# 936 ↔ Tier0 bridge

Source: `Svyable/erdos-tier0-abc` @ `c86cba2` (merged), file
`Tier0/Conditionals.lean`. Local source verified identical to the merged
commit (diff empty) by the verification pass Dec 10.

## The four theorems (exact)

```lean
theorem erdos_936_exp_plus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (2 ^ n + 1)}

theorem erdos_936_exp_minus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (2 ^ n - 1)}

theorem erdos_936_factorial_plus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n.factorial + 1)}

theorem erdos_936_factorial_minus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n.factorial - 1)}
```

- Exponential family: bound `n ≤ 64·K^4` where `K` is the `AbcAt` constant.
  (`n = 0` gives `2^0 − 1 = 0`, powerful vacuously.)
- Factorial family: via Cushing–Pascoe Thm 4.1 (`k = 1`); the bound is the
  `N` from `primorial_pow_mul_lt_factorial_eventually`. (`n = 0, 1` give
  `n! − 1 = 0`, powerful vacuously.)
- All 13 theorems in `Conditionals.lean` are Lean-checked with standard
  axioms only — see `checks/Conditionals2.log` (Dec 9 13:34, after the final
  file edit). The older `checks/Conditionals.log` (13:19) shows a broken
  intermediate state and is stale; do not cite it.

## The one-liner bridge

The catalog statement is `EventuallyNotPowerful a`, i.e.
`atTop.Eventually (fun n => ¬ (a n).Powerful)`. The Tier0 theorems prove
`Set.Finite {n | Powerful (a n)}`. These are the same claim: a set of
naturals is finite iff its complement is eventually everything, i.e. iff
`¬ Powerful (a n)` holds eventually. One standard finite↔cofinite step;
no mathematics is hiding in it.

## Port plan (trigger day)

When Alpöge's V2 effective abc discharges `AbcAt (1/2)`:

1. Port the four theorems from `Tier0/Conditionals.lean` here (plus the
   `Abc`/`Rad` dependencies they actually use — `abc_pow_half`,
   `rad_two_pow_mul_odd`, `primorial_pow_mul_lt_factorial_eventually`,
   `finite_of_forall_real_le`; do not vendor the whole Tier0 file blindly).
2. Add `Challenge.lean` — self-contained, Mathlib-only imports, no sibling
   imports (Palomar's canonical-Challenge gate; cf. the 514(ii) packaging
   failure). State the four `EventuallyNotPowerful` claims exactly as the
   catalog states them.
3. Add `Solution.lean` — the four theorems from the ported `AbcAt (1/2)`
   discharge, zero sorry, standard axioms only.
4. Add `comparator.json` naming the four theorems; fill `formalization.yaml`
   (repo + commit) and submit one Palomar entry per problem, or one bundled
   entry if the registry supports it — Sven's call at the time.
5. Repackage for conjectures.io separately: one import-free `Main.lean`
   per problem against their `Challenge.lean`, with the original AI chat
   logs — Sven's explicit per-action approval required before any claim.

## What NOT to do

- Do not re-prove the conditionals: they are proved. The only open lemma is
  `AbcAt (1/2)`.
- Do not submit the conditional theorems as a full close: a conditional
  result is internal research, not a submission-ready result (publication
  gate, Dec 8).
- Do not chase the factorial/exponential arguments further: the bounds are
  already sharp enough for finiteness; better bounds change nothing about
  the bounty.
