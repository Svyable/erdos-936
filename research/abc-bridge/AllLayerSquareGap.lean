import CubicPrimePowerLayers
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-!
# Elementary square gap for all prime-power Mersenne layers

Finite central-binomial coefficient algebra, not an imported square-repunit
classification. Rational arithmetic throughout; no analytic limit.
-/

namespace Erdos936.AllLayerSquareGap

open Erdos936.CubicPrimePowerLayers
open Finset Polynomial
open scoped BigOperators

def c (n : ℕ) : ℚ := (Nat.centralBinom n : ℚ) / 4 ^ n

@[simp] theorem c_zero : c 0 = 1 := by simp [c]

theorem c_pos (n : ℕ) : 0 < c n := by
  unfold c
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem c_rec (n : ℕ) : 2 * ((n : ℚ) + 1) * c (n + 1) = (2 * (n : ℚ) + 1) * c n := by
  have H : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
  calc
    _ = (((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ)) / (2 * 4 ^ n) := by
      unfold c
      rw [pow_succ]
      field_simp
      <;> ring
    _ = (2 * (n : ℚ) + 1) * c n := by
      rw [H]
      unfold c
      field_simp
      <;> ring

theorem c_succ_le (n : ℕ) : c (n + 1) ≤ c n := by
  have H : 2 * ((n : ℚ) + 1) * c (n + 1) ≤ 2 * ((n : ℚ) + 1) * c n := by
    rw [c_rec]
    exact mul_le_mul_of_nonneg_right (by linarith) (c_pos n).le
  exact le_of_mul_le_mul_left H (by positivity)

theorem c_le_half {n : ℕ} (hn : 0 < n) : c n ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n-1, by omega⟩
  induction k with
  | zero => norm_num [c, Nat.centralBinom]
  | succ k ih => exact (c_succ_le (k + 1)).trans ih

def conv (n : ℕ) : ℚ := ∑ ij ∈ Finset.antidiagonal n, c ij.1 * c ij.2
def weight (n : ℕ) : ℚ := ∑ ij ∈ Finset.antidiagonal n, (ij.1 : ℚ) * (c ij.1 * c ij.2)

theorem weight_double (n : ℕ) : 2 * weight n = (n : ℚ) * conv n := by
  have hswap : weight n =
      ∑ ij ∈ Finset.antidiagonal n, (ij.2 : ℚ) * (c ij.1 * c ij.2) := by
    unfold weight
    calc
      _ = ∑ ij ∈ Finset.antidiagonal n, (ij.swap.1 : ℚ) *
          (c ij.swap.1 * c ij.swap.2) :=
        (Finset.Nat.sum_antidiagonal_swap
          (f := fun ij => (ij.1 : ℚ) * (c ij.1 * c ij.2)) (n := n)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ij _
        simp only [Prod.fst_swap, Prod.snd_swap]
        ring
  calc
    2 * weight n = weight n +
        ∑ ij ∈ Finset.antidiagonal n, (ij.2 : ℚ) * (c ij.1 * c ij.2) := by
      rw [← hswap]
      ring
    _ = (n : ℚ) * conv n := by
      unfold weight conv
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      have H : (ij.1 : ℚ) + (ij.2 : ℚ) = n := by
        exact_mod_cast Finset.mem_antidiagonal.mp hij
      rw [← H]
      ring

theorem weight_step (n : ℕ) : 2 * weight (n + 1) = 2 * weight n + conv n := by
  unfold weight conv
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  push_cast
  linear_combination c ij.2 * c_rec ij.1

/-- The exact coefficient convolution for the square-root approximant. -/
theorem convolution_eq_one (n : ℕ) : conv n = 1 := by
  induction n with
  | zero => simp [conv, Finset.Nat.antidiagonal_zero]
  | succ n ih =>
    have H : ((n : ℚ) + 1) * conv (n + 1) =
        ((n : ℚ) + 1) * conv n := calc
      _ = 2 * weight (n + 1) := by simpa only [Nat.cast_succ] using (weight_double (n + 1)).symm
      _ = 2 * weight n + conv n := weight_step n
      _ = _ := by rw [weight_double]; ring
    exact (mul_left_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) H).trans ih

def trunc (h : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (h + 1), Polynomial.monomial i (c i)

theorem trunc_coeff (h k : ℕ) : (trunc h).coeff k = if k ≤ h then c k else 0 := by
  classical
  unfold trunc
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

theorem trunc_degree (h : ℕ) : (trunc h).natDegree ≤ h := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [trunc_coeff, if_neg (by omega)]

theorem trunc_coeff_nonneg (h k : ℕ) : 0 ≤ (trunc h).coeff k := by
  rw [trunc_coeff]
  split_ifs
  · exact (c_pos k).le
  · exact le_rfl

theorem trunc_coeff_le (h k : ℕ) : (trunc h).coeff k ≤ c k := by
  rw [trunc_coeff]
  split_ifs
  · exact le_rfl
  · exact (c_pos k).le

theorem sq_coeff_bounds (h k : ℕ) :
    0 ≤ (trunc h * trunc h).coeff k ∧ (trunc h * trunc h).coeff k ≤ 1 := by
  rw [Polynomial.coeff_mul]
  constructor
  · exact Finset.sum_nonneg fun ij _ =>
      mul_nonneg (trunc_coeff_nonneg h ij.1) (trunc_coeff_nonneg h ij.2)
  · rw [← convolution_eq_one k]
    unfold conv
    exact Finset.sum_le_sum fun ij _ =>
      mul_le_mul (trunc_coeff_le h ij.1) (trunc_coeff_le h ij.2)
        (trunc_coeff_nonneg h ij.2) (c_pos ij.1).le

theorem sq_coeff_top {h k : ℕ} (hk : k ≤ h) :
    (trunc h * trunc h).coeff k = 1 := by
  rw [Polynomial.coeff_mul, ← convolution_eq_one k]
  unfold conv
  apply Finset.sum_congr rfl
  intro ij hij
  have hs := Finset.mem_antidiagonal.mp hij
  rw [trunc_coeff, trunc_coeff, if_pos (by omega : ij.1 ≤ h), if_pos (by omega : ij.2 ≤ h)]

theorem geom_scaled (x : ℕ) (hx : x ≠ 0) (k : ℕ) :
    (geom x (k+1) : ℚ) =
      (x : ℚ)^k * ∑ i ∈ Finset.range (k+1), (1/(x : ℚ))^i := by
  have hxR : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have H : (x : ℚ)^(k+1) * (1/(x : ℚ))^(k+1) = 1 := by
      rw [← mul_pow]
      simp [hxR]
    rw [geom, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ih, Finset.sum_range_succ, mul_add, H, pow_succ]
    ring

theorem inverse_geom_bound {t : ℚ} (ht : 0 ≤ t) (ht2 : t ≤ 1/2) (h : ℕ) :
    (∑ k ∈ Finset.range h, t^k) ≤ 2 := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have H : (∑ k ∈ Finset.range h, t^(k+1)) =
        t * ∑ k ∈ Finset.range h, t^k := by
      simp_rw [pow_succ', Finset.mul_sum]
    rw [H]
    have hh := mul_le_mul_of_nonneg_left ih ht
    linarith

theorem power_cancel {x : ℚ} (hx : x ≠ 0) {h i : ℕ} (hi : i ≤ h) :
    x^h * (1/x)^i = x^(h-i) := by
  calc
    _ = (x^(h-i) * x^i) * (1/x)^i := by rw [← pow_add, Nat.sub_add_cancel hi]
    _ = x^(h-i) * (x^i * (1/x)^i) := by ring
    _ = _ := by rw [← mul_pow]; simp [hx]

/-- Every nonconstant term is an integer when 4^h divides x. -/
theorem term_integral {x h i : ℕ} (hd : 4^h ∣ x) (hi : i < h) :
    c i * (x : ℚ)^(h-i) =
      (↑(Nat.centralBinom i * (x^(h-i)/4^i)) : ℚ) := by
  have hdiv : 4^i ∣ x^(h-i) :=
    ((pow_dvd_pow 4 hi.le).trans hd).trans (dvd_pow_self x (by omega))
  have H : (x : ℚ)^(h-i) = (4 : ℚ)^i * (↑(x^(h-i)/4^i) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
  rw [H, Nat.cast_mul]
  unfold c
  have h4 : (4 : ℚ)^i ≠ 0 := by positivity
  field_simp
  <;> ring

/-- General finite square gap for odd-length repunits in a divisible base. -/
theorem geom_nonsquare_of_div {x h : ℕ} (hh : 0 < h) (hx : 8 ≤ x)
    (hd : 4^h ∣ x) : ¬ IsSquare (geom x (2*h+1)) := by
  let X : ℚ := x
  let t : ℚ := 1/X
  let T : ℚ := X^h * (trunc h).eval t
  let L : ℕ := geom x (2*h+1)
  have hX : 8 ≤ X := by exact_mod_cast hx
  have hX0 : 0 < X := by linarith
  have ht0 : 0 ≤ t := by positivity
  have ht8 : t ≤ 1/8 := by
    dsimp [t]
    apply (div_le_iff₀ hX0).mpr
    linarith
  have ht2 : t ≤ 1/2 := by linarith
  have hdeg : (trunc h * trunc h).natDegree < 2*h+1 := by
    have H : (trunc h * trunc h).natDegree ≤ (trunc h).natDegree + (trunc h).natDegree :=
      Polynomial.natDegree_mul_le
    have H' := trunc_degree h
    omega
  have hL : (L : ℚ) = X^(2*h) * ∑ i ∈ Finset.range (2*h+1), t^i :=
    geom_scaled x (by omega) (2*h)
  have hT2 : T*T = X^(2*h) *
      ∑ i ∈ Finset.range (2*h+1), (trunc h * trunc h).coeff i * t^i := by
    calc
      _ = X^(2*h) * (trunc h * trunc h).eval t := by
        dsimp [T]
        rw [Polynomial.eval_mul, two_mul, pow_add]
        ring
      _ = _ := by rw [Polynomial.eval_eq_sum_range' hdeg]
  let D : ℕ → ℚ := fun i => (1-(trunc h * trunc h).coeff i)*t^i
  have hD : (L : ℚ)-T*T = X^(2*h) * ∑ i ∈ Finset.range (2*h+1), D i := by
    rw [hL, hT2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [D]
    ring
  have hD0 : 0 ≤ (L : ℚ)-T*T := by
    rw [hD]
    apply mul_nonneg (pow_nonneg hX0.le _)
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (sub_nonneg.mpr (sq_coeff_bounds h i).2) (pow_nonneg ht0 _)
  have hTail : (∑ i ∈ Finset.range (2*h+1), D i) ≤ t^(h+1)*2 := by
    rw [show 2*h+1 = (h+1)+h by omega, Finset.sum_range_add]
    have hpre : (∑ i ∈ Finset.range (h+1), D i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      dsimp [D]
      rw [sq_coeff_top (Finset.mem_range_succ_iff.mp hi)]
      simp
    rw [hpre, zero_add]
    calc
      _ ≤ ∑ i ∈ Finset.range h, t^(h+1+i) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [D]
        exact mul_le_of_le_one_left (pow_nonneg ht0 _) (by
          have := (sq_coeff_bounds h (h+1+i)).1
          linarith)
      _ = t^(h+1) * ∑ i ∈ Finset.range h, t^i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_geom_bound ht0 ht2 h) (pow_nonneg ht0 _)
  have hunit : X^h*t^h = 1 := by
    rw [← mul_pow]
    dsimp [t]
    simp [hX0.ne']
  have hscale : X^(2*h)*(t^(h+1)*2) = X^h*(2*t) := by
    rw [two_mul, pow_add, pow_succ]
    calc
      _ = X^h*(X^h*t^h)*(2*t) := by ring
      _ = _ := by rw [hunit, mul_one]
  have hDupper : (L : ℚ)-T*T ≤ X^h/2 := calc
    _ ≤ X^(2*h)*(t^(h+1)*2) := by
      rw [hD]
      exact mul_le_mul_of_nonneg_left hTail (pow_nonneg hX0.le _)
    _ = X^h*(2*t) := hscale
    _ ≤ X^h/2 := by
      have H : 2*t ≤ 1/2 := by linarith
      calc _ ≤ X^h*(1/2) := mul_le_mul_of_nonneg_left H (pow_nonneg hX0.le _)
           _ = _ := by ring
  have hEval : (trunc h).eval t =
      ∑ i ∈ Finset.range (h+1), (trunc h).coeff i * t^i :=
    Polynomial.eval_eq_sum_range' (by have := trunc_degree h; omega) _
  have hEval1 : 1 ≤ (trunc h).eval t := by
    rw [hEval]
    have H := Finset.single_le_sum
      (f := fun i => (trunc h).coeff i*t^i)
      (fun i _ => mul_nonneg (trunc_coeff_nonneg h i) (pow_nonneg ht0 i))
      (show 0 ∈ Finset.range (h+1) by simp)
    simpa [trunc_coeff] using H
  have hTlower : X^h ≤ T := by
    dsimp [T]
    simpa using mul_le_mul_of_nonneg_left hEval1 (pow_nonneg hX0.le h)
  have hTsum : T = ∑ i ∈ Finset.range (h+1), c i * X^(h-i) := by
    dsimp [T]
    rw [hEval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hih := Finset.mem_range_succ_iff.mp hi
    rw [trunc_coeff, if_pos hih]
    calc
      _ = c i * (X^h*t^i) := by ring
      _ = _ := by rw [show X^h*t^i = X^(h-i) from power_cancel hX0.ne' hih]
  let u : ℕ := ∑ i ∈ Finset.range h, Nat.centralBinom i * (x^(h-i)/4^i)
  have hu : T = (u : ℚ)+c h := by
    rw [hTsum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    congr 1
    dsimp [u]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact term_integral hd (Finset.mem_range.mp hi)
  have hu0 : 0 ≤ (u : ℚ) := by positivity
  have hUT : (u : ℚ) < T := by linarith [c_pos h]
  have hT0 : 0 < T := by linarith
  have hTupper : T ≤ (u : ℚ)+1/2 := by linarith [c_le_half hh]
  have hLower : (u : ℚ)*(u : ℚ) < (L : ℚ) := by
    nlinarith [mul_pos (sub_pos.mpr hUT) (show 0 < T+(u:ℚ) by linarith)]
  have hUpper : (L : ℚ) < ((u : ℚ)+1)*((u : ℚ)+1) := by
    have H := mul_nonneg (sub_nonneg.mpr hTupper)
      (show 0 ≤ (u : ℚ)+1/2+T by linarith)
    nlinarith
  exact not_square_between (x := u) (by exact_mod_cast hLower) (by exact_mod_cast hUpper)

theorem mersenne_nonsquare {p : ℕ} (hp : 2 ≤ p) : ¬ IsSquare (2 ^ p - 1) := by
  have hm : (2 ^ p - 1) % 4 = 3 := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k + 2 := ⟨p-2, by omega⟩
    rw [hk, pow_add]
    have h : 1 ≤ (2 : ℕ)^k := Nat.one_le_two_pow
    norm_num
    omega
  rintro ⟨y, hy⟩
  have H := congrArg (fun v : ℕ => v%4) hy
  rw [hm, Nat.mul_mod] at H
  have H4 := Nat.mod_lt y (by decide : 0 < 4)
  interval_cases h : y%4 <;> norm_num [h] at H

/-- The local nonsquare gap is discharged for every prime and every layer. -/
theorem all_prime_layers_nonsquare (p j : ℕ) (hp : p.Prime) :
    ¬ IsSquare (layer p j) := by
  by_cases h2 : p = 2
  · subst p
    exact layer_two_nonsquare j
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two h2
  have hh1 : 0 < h := by have := hp.two_le; omega
  have hp3 : 3 ≤ p := by omega
  cases j with
  | zero =>
    have H : layer p 0 = 2 ^ p - 1 := by simpa using (layer_factor p 0).symm
    rw [H]
    exact mersenne_nonsquare hp.two_le
  | succ j =>
    let x := 2 ^ (p ^ (j+1))
    have hpow : p ≤ p^(j+1) := by
      simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ j+1 by omega)
    have hx : 8 ≤ x := by
      change 2^3 ≤ 2^(p^(j+1))
      exact Nat.pow_le_pow_right (by decide) (hp3.trans hpow)
    have hd : 4^h ∣ x := by
      change 4^h ∣ 2^(p^(j+1))
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
      exact pow_dvd_pow 2 (by omega)
    change ¬ IsSquare (geom x p)
    rw [show p = 2*h+1 by omega]
    exact geom_nonsquare_of_div hh1 hx hd

/-- All prime-power exponents, with no square-repunit premise. -/
theorem cubic_above_all_prime_powers {n : ℕ} (hn : 1 < n)
    (hpow : (2 ^ n - 1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ q ^ 3 ∣ 2 ^ (q - 1) - 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p ^ n.factorization p < q :=
  largest_power_cubic hn hpow (fun p j hp _ => all_prime_layers_nonsquare p j hp)

/-- Only the finiteness of cubic Wieferich primes remains as premise. -/
theorem powerful_exponent_dvd_factorial {B n : ℕ} (hn : n ≠ 0)
    (hpow : (2 ^ n - 1).Powerful)
    (hB : ∀ q : ℕ, q.Prime → q ^ 3 ∣ 2 ^ (q - 1) - 1 → q ≤ B) :
    n ∣ B.factorial :=
  exponent_dvd_factorial hn hpow (fun p j hp _ => all_prime_layers_nonsquare p j hp) hB

theorem eventual_of_cubic_bound {B : ℕ}
    (hB : ∀ q : ℕ, q.Prime → q ^ 3 ∣ 2 ^ (q - 1) - 1 → q ≤ B) :
    Erdos936.EventuallyNotPowerful (2 ^ · - 1) := by
  rw [Erdos936.EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨B.factorial+1, ?_⟩
  intro n hn hp
  have hd := powerful_exponent_dvd_factorial (by omega : n ≠ 0) hp hB
  have H := Nat.le_of_dvd (Nat.factorial_pos B) hd
  omega

end Erdos936.AllLayerSquareGap

#print axioms Erdos936.AllLayerSquareGap.c_rec
#print axioms Erdos936.AllLayerSquareGap.weight_double
#print axioms Erdos936.AllLayerSquareGap.weight_step
#print axioms Erdos936.AllLayerSquareGap.convolution_eq_one
#print axioms Erdos936.AllLayerSquareGap.trunc_coeff
#print axioms Erdos936.AllLayerSquareGap.sq_coeff_bounds
#print axioms Erdos936.AllLayerSquareGap.sq_coeff_top
#print axioms Erdos936.AllLayerSquareGap.geom_scaled
#print axioms Erdos936.AllLayerSquareGap.term_integral
#print axioms Erdos936.AllLayerSquareGap.geom_nonsquare_of_div
#print axioms Erdos936.AllLayerSquareGap.mersenne_nonsquare
#print axioms Erdos936.AllLayerSquareGap.all_prime_layers_nonsquare
#print axioms Erdos936.AllLayerSquareGap.cubic_above_all_prime_powers
#print axioms Erdos936.AllLayerSquareGap.powerful_exponent_dvd_factorial
#print axioms Erdos936.AllLayerSquareGap.eventual_of_cubic_bound
