/-- Erdős 936 — scaffold only.

This repo is the landing pad for the 936 quartet (n!±1, 2^n±1). No theorems
are proved here yet: the conditional proofs live in Svyable/erdos-tier0-abc,
and the one missing lemma is `AbcAt (1/2)` — abc itself. When that trigger
lands, the four theorems port here, `Challenge.lean` / `Solution.lean` /
`comparator.json` land with them, and the CI audit grows into the full
axiom audit. -/

/-- Scaffold marker: the first real content lands with the attack. -/
def Erdos936.scaffold : Unit := ()
