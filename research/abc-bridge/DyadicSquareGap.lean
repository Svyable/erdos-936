import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

namespace Erdos936.DyadicSquareGap

open scoped BigOperators
open Finset

/-- The normalized central binomial coefficients of (1-t)^(-1/2). -/
def c (n : ℕ) : ℚ := (n.centralBinom : ℚ) / 4^n

theorem c_zero : c 0 = 1 := by norm_num [c]

theorem c_pos (n : ℕ) : 0 < c n := by
  unfold c
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem c_lt_one {n : ℕ} (hn : n ≠ 0) : c n < 1 := by
  unfold c
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast Nat.centralBinom_lt_four_pow hn

theorem c_recurrence (n : ℕ) :
    ((n : ℚ)+1)*c (n+1) = ((n : ℚ)+1/2)*c n := by
  have h := congrArg (fun t : ℕ => (t : ℚ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  unfold c
  rw [pow_succ]
  have h4 : (4:ℚ)^n ≠ 0 := by positivity
  field_simp
  linarith

/-- Identify the coefficients with Mathlib's generalized binomial choice. -/
theorem choose_neg_half (n : ℕ) :
    Ring.choose (-1/2 : ℚ) n = (-1)^n * c n := by
  induction n with
  | zero => simp [c_zero]
  | succ n ih =>
    have h := Ring.choose_smul_choose (-1/2 : ℚ) (n:=n+1) (k:=n) (by omega)
    rw [show n+1-n = 1 by omega, Ring.choose_one_right] at h
    simp only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    rw [ih] at h
    have hr := c_recurrence n
    have hn : (n : ℚ)+1 ≠ 0 := by positivity
    apply (mul_left_cancel₀ hn)
    rw [h, pow_succ]
    linear_combination ((-1 : ℚ)^n) * hr

theorem choose_neg_one (n : ℕ) :
    Ring.choose (-1 : ℚ) n = (-1)^n := by
  rw [Ring.choose_neg', Ring.multichoose_one, Units.smul_def, zsmul_eq_mul, mul_one]
  exact Int.cast_negOnePow_natCast n

/-- The full convolution is constant, as an exact rational identity. -/
theorem convolution (n : ℕ) :
    (∑ ij ∈ antidiagonal n, c ij.1 * c ij.2) = 1 := by
  have h := Ring.add_choose_eq (r:=(-1/2 : ℚ)) (s:=(-1/2 : ℚ)) n (Commute.all _ _)
  rw [show (-1/2 : ℚ)+(-1/2) = -1 by norm_num,choose_neg_one] at h
  simp_rw [choose_neg_half] at h
  have hsum : (∑ ij ∈ antidiagonal n,
      ((-1 : ℚ)^ij.1 * c ij.1) * ((-1 : ℚ)^ij.2 * c ij.2)) =
        (-1 : ℚ)^n * ∑ ij ∈ antidiagonal n, c ij.1 * c ij.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro ij hij
    have he := mem_antidiagonal.mp hij
    rw [show ((-1 : ℚ)^ij.1 * c ij.1) * ((-1 : ℚ)^ij.2 * c ij.2) =
        (-1 : ℚ)^(ij.1+ij.2) * (c ij.1*c ij.2) by rw [pow_add]; ring,he]
  rw [hsum] at h
  exact (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℚ) ≠ 0)) (by simpa using h.symm))

/-- Polynomial of the first m+1 normalized central binomial terms. -/
noncomputable def trunc (m : ℕ) : Polynomial ℚ :=
  PowerSeries.trunc (m+1) (PowerSeries.mk c)

theorem trunc_coeff (m j : ℕ) :
    (trunc m).coeff j = if j ≤ m then c j else 0 := by
  simp [trunc,PowerSeries.coeff_trunc,Nat.lt_succ_iff]

/-- Low coefficients are exactly 1; high coefficients remain in [0,1]. -/
theorem truncated_square_coeff (m j : ℕ) :
    0 ≤ ((trunc m)^2).coeff j ∧
    ((trunc m)^2).coeff j ≤ 1 ∧
    (j ≤ m → ((trunc m)^2).coeff j = 1) := by
  rw [pow_two,Polynomial.coeff_mul]
  have nonneg (i : ℕ) : 0 ≤ (trunc m).coeff i := by
    rw [trunc_coeff]
    split_ifs <;> first | exact (c_pos i).le | exact le_rfl
  have le_c (i : ℕ) : (trunc m).coeff i ≤ c i := by
    rw [trunc_coeff]
    split_ifs <;> first | exact le_rfl | exact (c_pos i).le
  refine ⟨sum_nonneg (fun ij _ => mul_nonneg (nonneg ij.1) (nonneg ij.2)), ?_, ?_⟩
  · rw [← convolution j]
    exact sum_le_sum (fun ij _ => mul_le_mul (le_c ij.1) (le_c ij.2)
      (nonneg ij.2) (c_pos ij.1).le)
  · intro hj
    rw [← convolution j]
    apply sum_congr rfl
    intro ij hij
    have he := mem_antidiagonal.mp hij
    rw [trunc_coeff,trunc_coeff,if_pos (by omega : ij.1 ≤ m),if_pos (by omega : ij.2 ≤ m)]

#print axioms c_recurrence
#print axioms choose_neg_half
#print axioms choose_neg_one
#print axioms convolution
#print axioms truncated_square_coeff

end Erdos936.DyadicSquareGap
