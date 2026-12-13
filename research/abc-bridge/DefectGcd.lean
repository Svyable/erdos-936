import SparseDerivative
import Mathlib.Tactic.Ring

/-! Exact additive-defect obstruction for weighted arithmetic derivatives.
The donor definition and active-cofactor divisibility are from PR #5,
commit 06af067d8deffe71e1bef8c9ac2ff1ea4e4bf50c. No additivity premise. -/

open scoped BigOperators

namespace Erdos936.DefectGcd
open Erdos936.SparseDerivative

def defect (w : ℕ → ℤ) (a b : ℕ) : ℤ :=
  deriv w (a+b) - deriv w a - deriv w b

def wronskian (w : ℕ → ℤ) (a b : ℕ) : ℤ :=
  (a : ℤ) * deriv w b - (b : ℤ) * deriv w a

theorem wronskian_defect_identity (w : ℕ → ℤ) (a b : ℕ) :
    wronskian w a b =
      ((a+b : ℕ) : ℤ) * deriv w b - (b : ℤ) * deriv w (a+b) +
        (b : ℤ) * defect w a b := by
  unfold wronskian defect
  push_cast
  ring

/-- Every divisor of the third term that divides its derivative detects
exactly the same obstruction in the Wronskian and the additive residual. -/
theorem divisor_iff (w : ℕ → ℤ) (a b d : ℕ)
    (hc : a.Coprime b) (hd : d ∣ a+b)
    (hD : (d : ℤ) ∣ deriv w (a+b)) :
    ((d : ℤ) ∣ wronskian w a b) ↔ ((d : ℤ) ∣ defect w a b) := by
  have hbc : b.Coprime (a+b) := by
    rw [Nat.add_comm a b, Nat.coprime_self_add_right]
    exact hc.symm
  have hdb : d.Coprime b := hbc.symm.coprime_dvd_left hd
  have hdZ : (d : ℤ) ∣ ((a+b : ℕ) : ℤ) := by exact_mod_cast hd
  have hK : (d : ℤ) ∣
      ((a+b : ℕ) : ℤ) * deriv w b - (b : ℤ) * deriv w (a+b) :=
    dvd_sub (dvd_mul_of_dvd_left hdZ _) (dvd_mul_of_dvd_right hD _)
  have he := wronskian_defect_identity w a b
  constructor
  · intro hW
    have hprod : (d : ℤ) ∣ (b : ℤ) * defect w a b := by
      rw [show (b : ℤ) * defect w a b = wronskian w a b -
        (((a+b : ℕ) : ℤ) * deriv w b - (b : ℤ) * deriv w (a+b)) by
          rw [he]
          ring]
      exact dvd_sub hW hK
    have hnat := Int.natAbs_dvd_natAbs.mpr hprod
    simp only [Int.natAbs_natCast, Int.natAbs_mul] at hnat
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using hdb.dvd_of_dvd_mul_left hnat
  · intro h
    rw [he]
    exact dvd_add hK (dvd_mul_of_dvd_right h _)

/-- Exact equality of the two gcds, not just an implication from
additivity. The cofactor may be any divisor satisfying the two hypotheses. -/
theorem cofactor_gcd_eq (w : ℕ → ℤ) (a b d : ℕ)
    (hc : a.Coprime b) (hd : d ∣ a+b)
    (hD : (d : ℤ) ∣ deriv w (a+b)) :
    Nat.gcd d (wronskian w a b).natAbs =
      Nat.gcd d (defect w a b).natAbs := by
  have all (e : ℕ) (he : e ∣ d) :
      (e ∣ (wronskian w a b).natAbs) ↔
        (e ∣ (defect w a b).natAbs) := by
    have heZ : (e : ℤ) ∣ (d : ℤ) := by exact_mod_cast he
    have hh := divisor_iff w a b e hc (he.trans hd) (heZ.trans hD)
    constructor
    · intro h
      have hZ : (e : ℤ) ∣ wronskian w a b :=
        Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using h)
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (hh.mp hZ)
    · intro h
      have hZ : (e : ℤ) ∣ defect w a b :=
        Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using h)
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (hh.mpr hZ)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((all _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((all _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

/-- The active-prime cofactor is stronger than the ordinary radical
cofactor when some weights vanish. This theorem needs no extra equations. -/
theorem active_cofactor_gcd_eq (w : ℕ → ℤ) (a b : ℕ)
    (hc : a.Coprime b) (hn : a+b ≠ 0) :
    Nat.gcd ((a+b) / activeProduct w (a+b)) (wronskian w a b).natAbs =
      Nat.gcd ((a+b) / activeProduct w (a+b)) (defect w a b).natAbs := by
  apply cofactor_gcd_eq w a b _ hc
  · exact ⟨_, (Nat.div_mul_cancel (activeProduct_dvd hn)).symm⟩
  · exact activeCofactor_dvd_deriv w hn

/-- The exact ordinary radical-cofactor identity. -/
theorem radical_cofactor_gcd_eq (w : ℕ → ℤ) (a b : ℕ)
    (hc : a.Coprime b) (hn : a+b ≠ 0) :
    Nat.gcd ((a+b) / (∏ p ∈ (a+b).primeFactors, p)) (wronskian w a b).natAbs =
      Nat.gcd ((a+b) / (∏ p ∈ (a+b).primeFactors, p)) (defect w a b).natAbs := by
  apply cofactor_gcd_eq w a b _ hc
  · exact ⟨_, (Nat.div_mul_cancel (prod_primeFactors_dvd hn)).symm⟩
  · exact radicalCofactor_dvd_deriv w hn

/-- The unweighted derivative does not give full cofactor divisibility. -/
theorem ordinary_defect_falsifier :
    wronskian (fun _ => 1) 1 24 = 44 ∧
    defect (fun _ => 1) 1 24 = -34 ∧
    ¬ (5 : ℤ) ∣ wronskian (fun _ => 1) 1 24 := by
  decide +kernel

/-- Full cofactor divisibility does not require exact additivity. -/
theorem nonzero_defect_control :
    wronskian (fun p => if p = 3 then 3 else 1) 1 24 = 60 ∧
    defect (fun p => if p = 3 then 3 else 1) 1 24 = -50 ∧
    (5 : ℤ) ∣ wronskian (fun p => if p = 3 then 3 else 1) 1 24 := by
  decide +kernel

#print axioms wronskian_defect_identity
#print axioms divisor_iff
#print axioms cofactor_gcd_eq
#print axioms active_cofactor_gcd_eq
#print axioms radical_cofactor_gcd_eq
#print axioms ordinary_defect_falsifier
#print axioms nonzero_defect_control

end Erdos936.DefectGcd
