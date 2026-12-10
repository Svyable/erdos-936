# Erdős 936 — quartet (n!±1, 2^n±1): eventually not powerful

## Problem (one line)

Are there only finitely many `n` with `n!+1`, `n!−1`, `2^n+1`, or `2^n−1`
powerful? (A number is powerful if every prime dividing it divides it to
at least the second power.) The conjectures.io tasks ask for each of the four
sequences separately.

## Conjectures.io

- n!+1: https://conjectures.io/problems/erdos936-erdos-936-variants-factorial-add-one
- n!−1: https://conjectures.io/problems/erdos936-erdos-936-variants-factorial-sub-one
- 2^n+1: https://conjectures.io/problems/erdos936-erdos-936-variants-two-pow-add-one
- 2^n−1: https://conjectures.io/problems/erdos936-erdos-936-variants-two-pow-sub-one

**Live bounties (verified firsthand Dec 10 ~02:45 UTC): $1,985 + $1,985 +
$1,985 + $1,996 = $7,951 total.** Bounties float with TAO — the earlier
mine's ~$9,000 figure was corrected by the verification pass. All four
tasks: 0 attempts, open ("Nobody has attempted this").

**Nothing here is submitted or claimed on conjectures.io.** Sven signs up
later himself; any claim needs his explicit per-action approval.

## Exact statements (verbatim from the live problem pages)

where `EventuallyNotPowerful a := atTop.Eventually (fun n => ¬ (a n).Powerful)`
— "finitely many n with a(n) powerful":

- n!+1: `True ↔ Erdos936.EventuallyNotPowerful fun x => x.factorial + 1`
- n!−1: `True ↔ Erdos936.EventuallyNotPowerful fun x => x.factorial - 1`
- 2^n+1: `True ↔ Erdos936.EventuallyNotPowerful fun x => 2 ^ x + 1`
- 2^n−1: `True ↔ Erdos936.EventuallyNotPowerful fun x => 2 ^ x - 1`

## Adjacency — exact match to our Tier0 theorems

This is the one bounty target that matches our proved inventory exactly.
`Svyable/erdos-tier0-abc` (merged `c86cba2`, "Tier 0 Erdős reductions as
conditionals on single-ε abc (V1) (#1)"), file `Tier0/Conditionals.lean`,
proves all four, each from the single hypothesis `AbcAt (1/2 : ℝ)`:

- `erdos_936_exp_plus_of_abc (habc : AbcAt (1/2 : ℝ)) : Set.Finite {n : ℕ | Powerful (2 ^ n + 1)}` (bound `n ≤ 64·K^4`)
- `erdos_936_exp_minus_of_abc (habc : AbcAt (1/2 : ℝ)) : Set.Finite {n : ℕ | Powerful (2 ^ n - 1)}`
- `erdos_936_factorial_plus_of_abc (habc : AbcAt (1/2 : ℝ)) : Set.Finite {n : ℕ | Powerful (n.factorial + 1)}` (via Cushing–Pascoe Thm 4.1, `k = 1`)
- `erdos_936_factorial_minus_of_abc (habc : AbcAt (1/2 : ℝ)) : Set.Finite {n : ℕ | Powerful (n.factorial - 1)}`

`Set.Finite {n | Powerful (a n)}` is content-identical to
`EventuallyNotPowerful a` modulo the standard finite↔cofinite equivalence
— a one-liner. Same claim, same ε₀ = 1/2. Lean-checked, standard axioms
only (`propext`, `Classical.choice`, `Quot.sound`), merged CI `verify` =
success at `c86cba2`. See `research/936-TIER0-BRIDGE.md` for the bridge in
full.

## The ONE missing step

**`AbcAt (1/2)` — abc itself.** One missing lemma per problem, and it is the
same lemma four times. No further work on the 936 arguments is needed.

**Trigger to watch:** Alpöge's V2 effective abc landing and discharging
`AbcAt (1/2)` closes all four at once.

## Status

**GATED — not attack-ready, not submittable.** This repo is a landing pad:
when the trigger lands, the four theorems port here, `Challenge.lean` /
`Solution.lean` / `comparator.json` land with them, and the CI audit grows
into the full axiom audit. Until then there is no proof content here on
purpose — no placeholders, no sorry-marked stubs.

Note: the two 2^n problem pages already show "1 piece from 1 person" —
pieces (contributions) have been filed there by someone else. The pieces
track pays weight-proportional shares only if the problem later closes;
contributing our Tier0 conditionals as pieces needs Sven's call.

## Submission blockers (before ANY claim)

- "Test only · submissions disabled" sits on 321/324 catalog cards (likely a
  stale label, unverified).
- Every submission needs the *original* AI chat logs that produced the proof.
- NOT_NOVEL / prior formalization: a complete public proof predating
  acceptance disqualifies the reward.
- Conjectures.io wants one import-free `Main.lean` against their
  `Challenge.lean`; our repos import Mathlib/sibling modules and must be
  repackaged.
- Bounty figures drift with TAO; re-verify live at submission time.

## Files

- `Erdos936.lean` — scaffold root, containing only a scaffold marker (see its header).
- `research/936-TIER0-BRIDGE.md` — the Tier0 bridge, the finite↔cofinite
  step, and the port plan for trigger day.
- `formalization.yaml` — DRAFT Palomar metadata (fill repo/commit on tap).
- `lakefile.toml`, `lean-toolchain` — v4.35.0-rc2, Mathlib v4.35.0-rc2.
