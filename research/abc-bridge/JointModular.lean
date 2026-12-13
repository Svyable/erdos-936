import DefectGcd
import Mathlib.Tactic.Positivity

/-!
Joint modular compatibility for the two neighbors of a power of two.
Pasten's derivative is imported through #5; the exact defect bridge is #8.
The joint weight period concerns congruences, not exact additivity.
-/

namespace Erdos936.JointModular
open Erdos936.SparseDerivative

def cofactor (w : ℕ → ℤ) (M : ℕ) : ℕ :=
  M / activeProduct w M

def residual (w : ℕ → ℤ) (n M : ℕ) : ℤ :=
  deriv w M - deriv w (2^n)

def modulus (w : ℕ → ℤ) (n : ℕ) : ℕ :=
  cofactor w (2^n-1) * cofactor w (2^n+1)

def period (w : ℕ → ℤ) (n : ℕ) : ℕ :=
  modulus w n / (modulus w n).gcd n

def Compatible (w : ℕ → ℤ) (n : ℕ) : Prop :=
  ((cofactor w (2^n-1) : ℤ) ∣ residual w n (2^n-1)) ∧
  ((cofactor w (2^n+1) : ℤ) ∣ residual w n (2^n+1))

private theorem cofactor_dvd (w : ℕ → ℤ) {M : ℕ} (hM : M ≠ 0) :
    cofactor w M ∣ M :=
  ⟨_, (Nat.div_mul_cancel (activeProduct_dvd hM)).symm⟩

private theorem cofactor_pos (w : ℕ → ℤ) {M : ℕ} (hM : M ≠ 0) :
    0 < cofactor w M := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := cofactor_dvd w hM
  rw [hz] at h
  exact hM (Nat.zero_dvd.mp h)

private theorem power_ge_two {n : ℕ} (hn : n ≠ 0) : 2 ≤ 2^n :=
  Nat.le_of_dvd (by positivity) (dvd_pow_self 2 hn)

private theorem minus_coprime {n : ℕ} (hn : n ≠ 0) :
    (2^n : ℕ).Coprime (2^n-1) :=
  adjacent_coprime (Or.inr (by have := power_ge_two hn; omega))

private theorem plus_coprime (n : ℕ) : (2^n : ℕ).Coprime (2^n+1) :=
  adjacent_coprime (Or.inl rfl)

private theorem neighbor_coprime {n : ℕ} (hn : n ≠ 0) :
    (2^n-1 : ℕ).Coprime (2^n+1) := by
  have h := (minus_coprime hn).symm.coprime_dvd_right (dvd_pow_self 2 hn)
  rw [show (2^n+1 : ℕ) = (2^n-1)+2 by have := power_ge_two hn; omega,
    Nat.coprime_self_add_right]
  exact h

/-- The two defects are literally the two adjacent-triple defects,
with the minus equation oriented oppositely. -/
theorem residual_defect_bridge (w : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    residual w n (2^n+1) = Erdos936.DefectGcd.defect w 1 (2^n) ∧
    residual w n (2^n-1) = -Erdos936.DefectGcd.defect w 1 (2^n-1) := by
  have hone : deriv w 1 = 0 := by simp [deriv]
  have he : (1 + (2^n-1) : ℕ) = 2^n := by have := power_ge_two hn; omega
  constructor
  · rw [residual, Erdos936.DefectGcd.defect, hone, sub_zero, Nat.add_comm 1 (2^n)]
  · rw [residual, Erdos936.DefectGcd.defect, he, hone, sub_zero]
    ring

/-- A single adjacent modular equation is exactly a divisibility condition
on the weight at two; no cancellation among the other weights helps. -/
theorem power_residual_iff (w : ℕ → ℤ) {n M : ℕ}
    (hn : n ≠ 0) (hM : M ≠ 0) (hc : (2^n : ℕ).Coprime M) :
    ((cofactor w M : ℤ) ∣ residual w n M) ↔
      cofactor w M ∣ n * (w 2).natAbs := by
  have hD : (cofactor w M : ℤ) ∣ deriv w M := activeCofactor_dvd_deriv w hM
  have he : ((cofactor w M : ℤ) ∣ residual w n M) ↔
      ((cofactor w M : ℤ) ∣ deriv w (2^n)) := by
    constructor
    · intro h
      unfold residual at h
      have hh := dvd_sub hD h
      simpa only [sub_sub_cancel] using hh
    · intro h
      exact dvd_sub hD h
  rw [he, deriv_two_pow w hn]
  have hd : (2^n / 2 : ℕ) ∣ 2^n :=
    ⟨2, (Nat.div_mul_cancel (dvd_pow_self 2 hn)).symm⟩
  have hcop := (hc.symm.coprime_dvd_left (cofactor_dvd w hM)).coprime_dvd_right hd
  constructor
  · intro h
    have hh := Int.natAbs_dvd_natAbs.mpr h
    simp only [Int.natAbs_natCast, Int.natAbs_mul] at hh
    exact hcop.dvd_of_dvd_mul_left hh
  · intro h
    apply Int.natAbs_dvd_natAbs.mp
    simp only [Int.natAbs_natCast, Int.natAbs_mul]
    exact dvd_mul_of_dvd_right h _

/-- The elementary exact period of a scalar congruence. -/
theorem weight_period_iff (Q n x : ℕ) (hn : 0 < n) :
    Q ∣ n*x ↔ Q / Q.gcd n ∣ x := by
  let g := Q.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right Q hn
  have hQ : g * (Q/g) = Q := Nat.mul_div_cancel' (Nat.gcd_dvd_left Q n)
  have hN : g * (n/g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right Q n)
  have hc : (Q/g).Coprime (n/g) := Nat.gcd_div_gcd_div_gcd_of_pos_right hn
  change Q ∣ n*x ↔ Q/g ∣ x
  calc
    Q ∣ n*x ↔ g*(Q/g) ∣ g*((n/g)*x) := by rw [hQ, ← Nat.mul_assoc, hN]
    _ ↔ Q/g ∣ (n/g)*x := Nat.mul_dvd_mul_iff_left hg
    _ ↔ Q/g ∣ x := hc.dvd_mul_left

/-- Both signs must be paid for by the same coordinate: the exact modulus
is a product, not a maximum or a sum. -/
theorem joint_compatibility_iff (w : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    Compatible w n ↔ period w n ∣ (w 2).natAbs := by
  have hm0 : (2^n-1 : ℕ) ≠ 0 := by have := power_ge_two hn; omega
  have hp0 : (2^n+1 : ℕ) ≠ 0 := by omega
  have hm := power_residual_iff w hn hm0 (minus_coprime hn)
  have hp := power_residual_iff w hn hp0 (plus_coprime n)
  have hc := ((neighbor_coprime hn).coprime_dvd_left (cofactor_dvd w hm0)).coprime_dvd_right
    (cofactor_dvd w hp0)
  unfold Compatible period
  rw [hm, hp, ← weight_period_iff (modulus w n) n (w 2).natAbs (Nat.pos_of_ne_zero hn)]
  unfold modulus
  constructor
  · rintro ⟨h₁,h₂⟩
    exact hc.mul_dvd_of_dvd_of_dvd h₁ h₂
  · intro h
    exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩

private theorem odd_neighbors {n : ℕ} (hn : n ≠ 0) :
    (¬ 2 ∣ (2^n-1 : ℕ)) ∧ (¬ 2 ∣ (2^n+1 : ℕ)) := by
  have hd : 2 ∣ (2^n : ℕ) := dvd_pow_self 2 hn
  exact ⟨Nat.prime_two.coprime_iff_not_dvd.mp
    ((minus_coprime hn).coprime_dvd_left hd),
    Nat.prime_two.coprime_iff_not_dvd.mp ((plus_coprime n).coprime_dvd_left hd)⟩

private theorem activeProduct_eq_of_agree (v w : ℕ → ℤ) (M : ℕ)
    (hodd : ¬ 2 ∣ M) (h : ∀ p, p ≠ 2 → v p = w p) :
    activeProduct v M = activeProduct w M := by
  unfold activeProduct
  have he : M.primeFactors.filter (fun p => v p ≠ 0) =
      M.primeFactors.filter (fun p => w p ≠ 0) := by
    ext p
    by_cases hp : p ∈ M.primeFactors
    · have hn : p ≠ 2 := by
        intro eq
        subst p
        exact hodd (Nat.dvd_of_mem_primeFactors hp)
      simp [hp, h p hn]
    · simp [hp]
  rw [he]

/-- Changing the coordinate at two cannot change either odd cofactor. -/
theorem period_eq_of_odd_agree (v w : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p ≠ 2 → v p = w p) : period v n = period w n := by
  obtain ⟨hm,hp⟩ := odd_neighbors hn
  unfold period modulus cofactor
  rw [activeProduct_eq_of_agree v w _ hm h, activeProduct_eq_of_agree v w _ hp h]

/-- The lower bound is attained with all odd weights unchanged. Thus this
is an exact optimization result, not merely a necessary condition. -/
theorem least_nonzero_weight (w : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    0 < period w n ∧
    (∀ v : ℕ → ℤ, (∀ p, p ≠ 2 → v p = w p) →
      Compatible v n → v 2 ≠ 0 → period w n ≤ (v 2).natAbs) ∧
    ∃ v : ℕ → ℤ, (∀ p, p ≠ 2 → v p = w p) ∧
      Compatible v n ∧ v 2 = (period w n : ℤ) := by
  have hm0 : (2^n-1 : ℕ) ≠ 0 := by have := power_ge_two hn; omega
  have hQ : 0 < modulus w n :=
    Nat.mul_pos (cofactor_pos w hm0) (cofactor_pos w (by omega : (2^n+1 : ℕ) ≠ 0))
  have hpos : 0 < period w n := Nat.div_gcd_pos_of_pos_left n hQ
  refine ⟨hpos, ?_, ?_⟩
  · intro v hv hmod hnz
    have hd := (joint_compatibility_iff v hn).mp hmod
    rw [period_eq_of_odd_agree v w hn hv] at hd
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hd
  · let v : ℕ → ℤ := fun p => if p = 2 then (period w n : ℤ) else w p
    have hv : ∀ p, p ≠ 2 → v p = w p := by intro p hp; simp [v,hp]
    refine ⟨v,hv,?_,by simp [v]⟩
    apply (joint_compatibility_iff v hn).mpr
    rw [period_eq_of_odd_agree v w hn hv]
    simp [v]

/-- A larger modulus cannot improve the scalar period. -/
theorem weight_period_mono (Q R n : ℕ) (hn : 0 < n) (h : Q ∣ R) :
    Q / Q.gcd n ∣ R / R.gcd n := by
  apply (weight_period_iff Q n _ hn).mp
  exact h.trans ((weight_period_iff R n _ hn).mpr (dvd_refl _))

private theorem cofactor_support_mono (v w : ℕ → ℤ) {M : ℕ} (hM : M ≠ 0)
    (hodd : ¬ 2 ∣ M) (h : ∀ p, p ≠ 2 → v p ≠ 0 → w p ≠ 0) :
    cofactor w M ∣ cofactor v M := by
  have hd : activeProduct v M ∣ activeProduct w M := by
    unfold activeProduct
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨hpf,hv⟩ := Finset.mem_filter.mp hp
    have hne : p ≠ 2 := by
      intro he
      subst p
      exact hodd (Nat.dvd_of_mem_primeFactors hpf)
    exact Finset.mem_filter.mpr ⟨hpf,h p hne hv⟩
  unfold cofactor
  exact Nat.div_dvd_div_left (activeProduct_dvd hM) hd

/-- Removing active odd primes never helps the simultaneous congruence
optimization, even if all surviving weights are changed. -/
theorem joint_period_support_mono (v w : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p ≠ 2 → v p ≠ 0 → w p ≠ 0) :
    period w n ∣ period v n := by
  have hm0 : (2^n-1 : ℕ) ≠ 0 := by have := power_ge_two hn; omega
  have hp0 : (2^n+1 : ℕ) ≠ 0 := by omega
  obtain ⟨hm,hp⟩ := odd_neighbors hn
  unfold period
  apply weight_period_mono _ _ _ (Nat.pos_of_ne_zero hn)
  unfold modulus
  exact Nat.mul_dvd_mul (cofactor_support_mono v w hm0 hm h)
    (cofactor_support_mono v w hp0 hp h)

-- At n=6 with no active odd primes, the individual periods are 21 and 65.
-- Their maximum does not suffice: the simultaneous period is 1365.
def controlWeights (p : ℕ) : ℤ := if p = 2 then 65 else 0

theorem product_not_max_control :
    cofactor controlWeights (2^6-1) = 63 ∧
    cofactor controlWeights (2^6+1) = 65 ∧
    period controlWeights 6 = 1365 ∧
    ((cofactor controlWeights (2^6+1) : ℤ) ∣ residual controlWeights 6 (2^6+1)) ∧
    ¬ Compatible controlWeights 6 := by
  unfold Compatible
  decide +kernel

#print axioms residual_defect_bridge
#print axioms power_residual_iff
#print axioms weight_period_iff
#print axioms joint_compatibility_iff
#print axioms period_eq_of_odd_agree
#print axioms least_nonzero_weight
#print axioms weight_period_mono
#print axioms joint_period_support_mono
#print axioms product_not_max_control

end Erdos936.JointModular
