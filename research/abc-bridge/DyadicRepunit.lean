import DyadicSquareGap
import Mathlib.Algebra.Ring.GeomSum

namespace Erdos936.DyadicSquareGap
open Finset
open scoped BigOperators

/-- Integer-base repunit with odd length 2m+1. -/
def repunit (m x : ℕ) : ℕ := ∑ i ∈ range (2*m+1), x^i

noncomputable def root (m : ℕ) (x : ℚ) : ℚ :=
  x^m * (trunc m).eval x⁻¹

private theorem pow_mul_inv_pow {x : ℚ} (hx : x ≠ 0) {a b : ℕ}
    (h : b ≤ a) : x^a * (x⁻¹)^b = x^(a-b) := by
  have he : x^a = x^(a-b)*x^b := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [he,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hx),mul_one]

theorem root_sum (m : ℕ) {x : ℚ} (hx : x ≠ 0) :
    root m x = ∑ i ∈ range (m+1), c i * x^(m-i) := by
  unfold root trunc
  have he := PowerSeries.eval₂_trunc_eq_sum_range x⁻¹ (RingHom.id ℚ) (m+1) (PowerSeries.mk c)
  change (PowerSeries.trunc (m+1) (PowerSeries.mk c)).eval x⁻¹ = _ at he
  simp only [RingHom.id_apply,PowerSeries.coeff_mk] at he
  rw [he,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm,pow_mul_inv_pow hx (Nat.le_of_lt_succ (mem_range.mp hi))]

private theorem root_sq_sum (m : ℕ) {x : ℚ} (hx : x ≠ 0) :
    (root m x)^2 =
      ∑ i ∈ range (2*m+1), ((trunc m)^2).coeff i * x^(2*m-i) := by
  have hd : (trunc m).natDegree ≤ m := by
    unfold trunc
    exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  have hd2 : ((trunc m)^2).natDegree < 2*m+1 := by
    rw [pow_two]
    have h := Polynomial.natDegree_mul_le (p:=trunc m) (q:=trunc m)
    omega
  unfold root
  rw [mul_pow,← pow_mul,mul_comm m 2,← Polynomial.eval_pow,
    Polynomial.eval_eq_sum_range' hd2,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm,pow_mul_inv_pow hx (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Uniform error bound: no analytic convergence theorem is needed. -/
theorem root_error_bounds (m : ℕ) {x : ℚ} (hx : 0 < x) :
    0 ≤ (∑ i ∈ range (2*m+1), x^i) - (root m x)^2 ∧
    (∑ i ∈ range (2*m+1), x^i) - (root m x)^2 ≤ ∑ i ∈ range m,x^i := by
  rw [root_sq_sum m hx.ne']
  have hr : (∑ i ∈ range (2*m+1), x^i) =
      ∑ i ∈ range (2*m+1), x^(2*m-i) := by
    simpa using (sum_range_reflect (fun i => x^i) (2*m+1)).symm
  rw [hr,← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i _
    exact sub_nonneg.mpr (mul_le_of_le_one_left (pow_nonneg hx.le _)
      (truncated_square_coeff m i).2.1)
  · rw [show 2*m+1 = (m+1)+m by omega,sum_range_add]
    -- The leading m+1 coefficients of the squared truncation are exactly one.
    have hz : (∑ i ∈ range (m+1),
        (x^(2*m-i) - ((trunc m)^2).coeff i*x^(2*m-i))) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [(truncated_square_coeff m i).2.2 (Nat.le_of_lt_succ (mem_range.mp hi)),one_mul,sub_self]
    rw [hz,zero_add]
    calc
      _ ≤ ∑ i ∈ range m, x^(2*m-(m+1+i)) := by
        apply sum_le_sum
        intro i _
        exact sub_le_self _ (mul_nonneg (truncated_square_coeff m (m+1+i)).1 (pow_nonneg hx.le _))
      _ = ∑ i ∈ range m, x^(m-1-i) := by
        apply sum_congr rfl
        intro i hi
        congr 1
        omega
      _ = _ := sum_range_reflect (fun i => x^i) m

theorem root_ge_leading (m : ℕ) {x : ℚ} (hx : 0 < x) :
    x^m ≤ root m x := by
  rw [root_sum m hx.ne']
  have h := single_le_sum
    (f:=fun i => c i*x^(m-i))
    (fun i _ => mul_nonneg (c_pos i).le (pow_nonneg hx.le _))
    (show 0 ∈ range (m+1) by simp)
  simpa [c_zero] using h

/-- Integer numerator after clearing the central-binomial denominator. -/
def scaledRoot (m x : ℕ) : ℕ :=
  ∑ i ∈ range (m+1), i.centralBinom * 4^(m-i) * x^(m-i)

theorem cast_scaledRoot (m : ℕ) {x : ℕ} (hx : x ≠ 0) :
    (scaledRoot m x : ℚ) = (4:ℚ)^m * root m x := by
  have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  rw [root_sum m hxQ,mul_sum]
  unfold scaledRoot
  push_cast
  apply sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have hp : (4:ℚ)^m = 4^(m-i)*4^i := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [hp]
  unfold c
  field_simp

/-- Every nonconstant summand is divisible by 4^m. -/
theorem scaledRoot_remainder (m x : ℕ) (hd : 4^m ∣ x) :
    ∃ a : ℕ, scaledRoot m x = 4^m*a + m.centralBinom := by
  have H : 4^m ∣ ∑ i ∈ range m, i.centralBinom*4^(m-i)*x^(m-i) := by
    apply Finset.dvd_sum
    intro i hi
    have hn : m-i ≠ 0 := by have := mem_range.mp hi; omega
    exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self x hn)) _
  obtain ⟨a,ha⟩ := H
  refine ⟨a,?_⟩
  unfold scaledRoot
  rw [sum_range_succ,ha]
  simp

/-- The integer square-gap certificate, independent of the donor module. -/
theorem integer_gap {N D S A : ℕ}
    (hlo : D*A < S) (hhi : S < D*(A+1))
    (hl : S^2 ≤ D^2*N) (hu : D^2*N < (S+1)^2) :
    ¬ ∃ y : ℕ, N = y^2 := by
  rintro ⟨y,hy⟩
  have he : D^2*N = (D*y)^2 := by rw [hy]; ring
  rw [he] at hl hu
  have h1 : S ≤ D*y := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hl
  have h2 : D*y < S+1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hu
  have hY : D*y = S := by omega
  have hA : A < y := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D h
    omega
  have hB : y < A+1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D h
    omega
  omega

/-- General large-base odd repunit nonsquareness; only a divisibility
condition and an explicit base bound are used. -/
theorem repunit_nonsquare (m x : ℕ) (hm : m ≠ 0)
    (hd : 4^m ∣ x) (hlarge : 4^m+1 < x) :
    ¬ ∃ y : ℕ, repunit m x = y^2 := by
  have hx : 0 < x := by omega
  have hxQ : 0 < (x:ℚ) := by exact_mod_cast hx
  let D : ℚ := 4^m
  let P := root m (x:ℚ)
  let N : ℚ := repunit m x
  let S : ℚ := scaledRoot m x
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : (x:ℚ)^m ≤ P := root_ge_leading m hxQ
  have hPn : 0 ≤ P := (pow_nonneg hxQ.le m).trans hP
  have hS : S = D*P := cast_scaledRoot m hx.ne'
  have hN : N = ∑ i ∈ range (2*m+1), (x:ℚ)^i := by simp [N,repunit]
  have hE := root_error_bounds m hxQ
  rw [← hN] at hE
  change 0 ≤ N-P^2 ∧ N-P^2 ≤ ∑ i ∈ range m,(x:ℚ)^i at hE
  let T := ∑ i ∈ range m,(x:ℚ)^i
  have hT : 0 ≤ T := sum_nonneg fun _ _ => pow_nonneg hxQ.le _
  have hgeom : T*((x:ℚ)-1) = (x:ℚ)^m-1 := geom_sum_mul (x:ℚ) m
  have hDX : D < (x:ℚ)-1 := by
    dsimp [D]
    have hh : (4:ℚ)^m+1 < (x:ℚ) := by exact_mod_cast hlarge
    linarith
  have hDT : D*T < (x:ℚ)^m := by
    calc
      D*T ≤ ((x:ℚ)-1)*T := mul_le_mul_of_nonneg_right hDX.le hT
      _ = (x:ℚ)^m-1 := by rw [mul_comm, hgeom]
      _ < (x:ℚ)^m := by linarith
  have hDP : D*(N-P^2) < P :=
    (mul_le_mul_of_nonneg_left hE.2 hD.le).trans_lt (hDT.trans_le hP)
  have hlow : S^2 ≤ D^2*N := by
    rw [hS]
    have H := mul_nonneg (sq_nonneg D) hE.1
    nlinarith
  have hupp : D^2*N < (S+1)^2 := by
    rw [hS]
    have H := mul_lt_mul_of_pos_left hDP hD
    have hn := mul_nonneg hD.le hPn
    nlinarith
  obtain ⟨a,ha⟩ := scaledRoot_remainder m x hd
  have hb := Nat.centralBinom_pos m
  have hlt := Nat.centralBinom_lt_four_pow hm
  have hlo : 4^m*a < scaledRoot m x := by omega
  have hhi : scaledRoot m x < 4^m*(a+1) := by rw [ha,Nat.mul_add,Nat.mul_one]; omega
  apply integer_gap hlo hhi
  · dsimp [S,D,N] at hlow
    exact_mod_cast hlow
  · dsimp [S,D,N] at hupp
    exact_mod_cast hupp

#print axioms root_sum
#print axioms root_error_bounds
#print axioms root_ge_leading
#print axioms cast_scaledRoot
#print axioms scaledRoot_remainder
#print axioms integer_gap
#print axioms repunit_nonsquare
end Erdos936.DyadicSquareGap
