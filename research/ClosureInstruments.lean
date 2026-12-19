import Mathlib

/- Research candidate: not yet replayed. No global conjecture is asserted. -/
namespace Erdos936.ClosureInstruments

def Powerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ q : ℕ, Nat.Prime q → q ∣ m → q ^ 2 ∣ m

def Witness (m q : ℕ) : Prop :=
  Nat.Prime q ∧ q ∣ m ∧ ¬ q ^ 2 ∣ m

theorem witness_sound {m q : ℕ} (h : Witness m q) :
    ¬ Powerful m := by
  intro hp
  exact h.2.2 (hp.2 q h.1 h.2.1)

def Certified (good : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → good n

theorem join {good : ℕ → Prop} {lo mid hi : ℕ}
    (left : Certified good lo mid)
    (right : Certified good mid hi) :
    Certified good lo hi := by
  intro n hlo hhi
  by_cases h : n < mid
  · exact left n hlo h
  · exact right n (Nat.le_of_not_gt h) hhi

theorem counterexample_survives {good : ℕ → Prop}
    {lo mid hi n : ℕ} (hlo : lo ≤ n) (hhi : n < hi)
    (bad : ¬ good n) :
    (lo ≤ n ∧ n < mid ∧ ¬ good n) ∨
    (mid ≤ n ∧ n < hi ∧ ¬ good n) := by
  by_cases h : n < mid
  · exact Or.inl ⟨hlo, h, bad⟩
  · exact Or.inr ⟨Nat.le_of_not_gt h, hhi, bad⟩

theorem seam_required :
    ¬ Certified (fun n => n ≠ 5) 4 7 := by
  intro h
  exact h 5 (by decide) (by decide) rfl

theorem tail_of_projection
    (bad componentBad : ℕ → Prop) (project bound : ℕ → ℕ)
    (transport : ∀ n, 2 ≤ n → bad n → componentBad (project n))
    (escape : ∀ B n, bound B < n → B < project n)
    (tail : ∃ B, ∀ d, B < d → ¬ componentBad d) :
    ∃ N, ∀ n, N ≤ n → ¬ bad n := by
  obtain ⟨B, hB⟩ := tail
  refine ⟨max 2 (bound B + 1), ?_⟩
  intro n hn hb
  have h2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have h1 : bound B + 1 ≤ n := le_trans (le_max_right _ _) hn
  exact hB (project n) (escape B n (by omega)) (transport n h2 hb)

theorem assemble {good : ℕ → Prop} {lo mid : ℕ}
    (finite : Certified good lo mid)
    (tail : ∀ n, mid ≤ n → good n) :
    ∀ n, lo ≤ n → good n := by
  intro n hn
  by_cases h : n < mid
  · exact finite n hn h
  · exact tail n (Nat.le_of_not_gt h)

#print axioms witness_sound
#print axioms join
#print axioms counterexample_survives
#print axioms seam_required
#print axioms tail_of_projection
#print axioms assemble

end Erdos936.ClosureInstruments
