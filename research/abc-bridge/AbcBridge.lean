import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Primorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Nat Finset

/-! Copies of the definitions we plug into. -/

namespace Nat
/-- Copied from Formal Conjectures `FormalConjecturesForMathlib/Data/Nat/Full.lean`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
/-- Copied from Formal Conjectures. -/
abbrev Powerful : ℕ → Prop := (2).Full
end Nat

/-- Copied from Formal Conjectures `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Erdos936
/-- Copied from Formal Conjectures `ErdosProblems/936.lean`. -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)
end Erdos936

namespace AbcInequalityRationals.AbcStatement
/-- Copied verbatim from Alpöge's `AbcInequalityRationals.lean` (statements-only release). -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Copied verbatim from Alpöge's `AbcInequalityRationals.lean`. -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)
end AbcInequalityRationals.AbcStatement

namespace AbcInequalityRationals
def Statement : Prop := AbcStatement.AbcInequality
end AbcInequalityRationals

namespace AbcBridge

open AbcInequalityRationals.AbcStatement

/-! ## Bridging definitions -/

/-- **Weak abc** ("abc below exponent two"): for some `ε < 1` the abc inequality
`c ≤ K · rad(abc)^(1+ε)` holds. This is strictly weaker than abc and is exactly what
the four Erdős 936 variants need. -/
def WeakAbc : Prop := ∃ ε K : ℝ, 0 ≤ ε ∧ ε < 1 ∧ NaturalInequalityAt ε K

/-- Infinitely many primes are not Wieferich primes (base 2). Open unconditionally;
Silverman (1988) proved it from abc. -/
def InfinitelyManyNonWieferich : Prop := {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite

theorem weakAbc_of_abcInequality (h : AbcInequalityRationals.Statement) : WeakAbc :=
  ⟨1 / ((1 : ℕ) + 1 : ℝ), _, by positivity, by norm_num, h 1⟩

/-! ## Radical lemmas -/

lemma rad_dvd_of_subset {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    naturalRadical m ∣ naturalRadical n :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

lemma rad_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_mul_dvd (a b : ℕ) : naturalRadical (a * b) ∣ naturalRadical a * naturalRadical b := by
  classical
  have hsub : (a * b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    rcases (Nat.Prime.dvd_mul hp'.1).mp hp'.2.1 with h | h
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hp'.1, h, fun h0 => hp'.2.2 (by simp [h0])⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp'.1, h, fun h0 => hp'.2.2 (by simp [h0])⟩)
  have h1 : naturalRadical (a * b) ∣ ∏ p ∈ a.primeFactors ∪ b.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h2 : (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) ∣ naturalRadical a * naturalRadical b := by
    rw [naturalRadical, naturalRadical, ← Finset.prod_union_inter]
    exact Dvd.intro _ rfl
  exact h1.trans h2

lemma rad_mul_le (a b : ℕ) : naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b :=
  Nat.le_of_dvd (Nat.mul_pos (rad_pos a) (rad_pos b)) (rad_mul_dvd a b)

@[simp] lemma rad_one : naturalRadical 1 = 1 := by simp [naturalRadical]

lemma rad_two_pow_le (n : ℕ) : naturalRadical (2 ^ n) ≤ 2 := by
  have h : naturalRadical (2 ^ n) ∣ ∏ p ∈ ({2} : Finset ℕ), p := by
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    simp [(Nat.prime_dvd_prime_iff_eq hp'.1 Nat.prime_two).mp (hp'.1.dvd_of_dvd_pow hp'.2.1)]
  simpa using Nat.le_of_dvd (by norm_num) h

lemma rad_factorial_le (n : ℕ) : naturalRadical (n !) ≤ 4 ^ n := by
  have h : naturalRadical (n !) ∣ primorial n := by
    rw [primorial_eq_prod_primesLE, ← primeFactors_primorial]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp'.1,
      (hp'.1.dvd_primorial_iff).mpr ((hp'.1.dvd_factorial).mp hp'.2.1), primorial_ne_zero n⟩
  exact (Nat.le_of_dvd (primorial_pos n) h).trans (primorial_le_four_pow n)

lemma rad_sq_le_of_powerful {m : ℕ} (hm : m ≠ 0) (h : m.Powerful) : naturalRadical m ^ 2 ≤ m := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
  rw [naturalRadical, ← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  apply pow_dvd_pow
  exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hm).mp (h p hp)

/-! ## The analytic core -/

/-- If `c ≤ K r^(1+ε)` with `ε < 1` and `r² ≤ B c`, then `c` is bounded in terms of `K, B`. -/
lemma core {ε K B c r : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hc : 0 < c) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (habc : c ≤ K * r ^ (1 + ε)) (hrB : r ^ 2 ≤ B * c) :
    c ≤ K ^ (2 / (1 - ε)) * B ^ ((1 + ε) / (1 - ε)) := by
  set γ := (1 + ε) / 2 with hγ
  set δ := (1 - ε) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hBc : 0 ≤ B * c := mul_nonneg hB hc.le
  have hrpow : 0 ≤ r ^ (1 + ε) := Real.rpow_nonneg hr _
  have hK : 0 < K := by
    by_contra hK
    push Not at hK
    have : K * r ^ (1 + ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK hrpow
    linarith
  -- r ≤ (B c)^(1/2)
  have hr2 : r ≤ Real.sqrt (B * c) := by
    rw [← Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt hrB
  have hr3 : r ^ (1 + ε) ≤ B ^ γ * c ^ γ := by
    calc r ^ (1 + ε) ≤ (Real.sqrt (B * c)) ^ (1 + ε) :=
          Real.rpow_le_rpow hr hr2 (by linarith)
      _ = (B * c) ^ γ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hBc]; congr 1; rw [hγ]; ring
      _ = B ^ γ * c ^ γ := Real.mul_rpow hB hc.le
  have hcγ : 0 < c ^ γ := Real.rpow_pos_of_pos hc _
  have hsplit : c = c ^ γ * c ^ δ := by
    rw [← Real.rpow_add hc]; conv_lhs => rw [← Real.rpow_one c]
    congr 1; rw [hγ, hδ]; ring
  have h4 : c ^ δ ≤ K * B ^ γ := by
    have : c ^ γ * c ^ δ ≤ c ^ γ * (K * B ^ γ) := by
      calc c ^ γ * c ^ δ = c := hsplit.symm
        _ ≤ K * r ^ (1 + ε) := habc
        _ ≤ K * (B ^ γ * c ^ γ) := mul_le_mul_of_nonneg_left hr3 hK.le
        _ = c ^ γ * (K * B ^ γ) := by ring
    exact le_of_mul_le_mul_left this hcγ
  have h5 : (c ^ δ) ^ (1 / δ) ≤ (K * B ^ γ) ^ (1 / δ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) h4 (by positivity)
  rw [← Real.rpow_mul hc.le, mul_one_div_cancel hδpos.ne', Real.rpow_one,
    Real.mul_rpow hK.le (Real.rpow_nonneg hB _), ← Real.rpow_mul hB] at h5
  convert h5 using 3
  · rw [hδ]; field_simp
  · rw [hγ, hδ]; field_simp

/-- Specialisation used for all four sequences: the abc triple has a powerful member,
the rest of the triple contributes at most `R` to the radical. -/
lemma bound_of_abc {ε K : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (h : NaturalInequalityAt ε K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (habc : a + b = c)
    (hR : (naturalRadical (a * b * c) : ℝ) ^ 2 ≤ (R : ℝ) * c) :
    (c : ℝ) ≤ K ^ (2 / (1 - ε)) * (R : ℝ) ^ ((1 + ε) / (1 - ε)) :=
  core hε0 hε1 (by exact_mod_cast (show 0 < c by omega)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (h a b c ha hb hab habc) hR

/-! ## Erdős 936 from weak abc -/

section variants

variable {ε K : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (h : NaturalInequalityAt ε K)
include hε0 hε1 h

omit hε0 hε1 h in
lemma eventually_two_pow_gt (M : ℝ) : ∀ᶠ n : ℕ in atTop, M < (2 : ℝ) ^ n :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop M

theorem two_pow_add_one : Erdos936.EventuallyNotPowerful (2 ^ · + 1) := by
  filter_upwards [eventually_two_pow_gt
    (K ^ (2 / (1 - ε)) * ((4 : ℕ) : ℝ) ^ ((1 + ε) / (1 - ε))), eventually_ge_atTop 1] with n hn hn1
  intro hpow
  have hc0 : 2 ^ n + 1 ≠ 0 := Nat.succ_ne_zero _
  have hr : naturalRadical (2 ^ n * 1 * (2 ^ n + 1)) ≤ 2 * naturalRadical (2 ^ n + 1) := by
    calc naturalRadical (2 ^ n * 1 * (2 ^ n + 1))
        ≤ naturalRadical (2 ^ n * 1) * naturalRadical (2 ^ n + 1) := rad_mul_le _ _
      _ ≤ 2 * naturalRadical (2 ^ n + 1) := by
          rw [mul_one]; exact Nat.mul_le_mul_right _ (rad_two_pow_le n)
  have hR : (naturalRadical (2 ^ n * 1 * (2 ^ n + 1)) : ℝ) ^ 2 ≤ ((4 : ℕ) : ℝ) * ((2 ^ n + 1 : ℕ) : ℝ) := by
    have h1 := rad_sq_le_of_powerful hc0 hpow
    have : naturalRadical (2 ^ n * 1 * (2 ^ n + 1)) ^ 2 ≤ 4 * (2 ^ n + 1) := by
      calc _ ≤ (2 * naturalRadical (2 ^ n + 1)) ^ 2 := Nat.pow_le_pow_left hr 2
        _ = 4 * naturalRadical (2 ^ n + 1) ^ 2 := by ring
        _ ≤ 4 * (2 ^ n + 1) := Nat.mul_le_mul_left _ h1
    exact_mod_cast this
  have := bound_of_abc hε0 hε1 h (by positivity) one_pos (Nat.coprime_one_right _) rfl hR
  push_cast at this
  linarith

theorem two_pow_sub_one : Erdos936.EventuallyNotPowerful (2 ^ · - 1) := by
  filter_upwards [eventually_two_pow_gt
    (K ^ (2 / (1 - ε)) * ((4 : ℕ) : ℝ) ^ ((1 + ε) / (1 - ε))), eventually_ge_atTop 1] with n hn hn1
  intro hpow
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
  have ha0 : 2 ^ n - 1 ≠ 0 := by omega
  have hsum : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  have hr : naturalRadical ((2 ^ n - 1) * 1 * 2 ^ n) ≤ naturalRadical (2 ^ n - 1) * 2 := by
    calc naturalRadical ((2 ^ n - 1) * 1 * 2 ^ n)
        ≤ naturalRadical ((2 ^ n - 1) * 1) * naturalRadical (2 ^ n) := rad_mul_le _ _
      _ ≤ naturalRadical (2 ^ n - 1) * 2 := by
          rw [mul_one]; exact Nat.mul_le_mul_left _ (rad_two_pow_le n)
  have hR : (naturalRadical ((2 ^ n - 1) * 1 * 2 ^ n) : ℝ) ^ 2 ≤ ((4 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) := by
    have h1 := rad_sq_le_of_powerful ha0 hpow
    have : naturalRadical ((2 ^ n - 1) * 1 * 2 ^ n) ^ 2 ≤ 4 * 2 ^ n := by
      calc _ ≤ (naturalRadical (2 ^ n - 1) * 2) ^ 2 := Nat.pow_le_pow_left hr 2
        _ = 4 * naturalRadical (2 ^ n - 1) ^ 2 := by ring
        _ ≤ 4 * (2 ^ n - 1) := Nat.mul_le_mul_left _ h1
        _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast this
  have := bound_of_abc hε0 hε1 h (by omega) one_pos (Nat.coprime_one_right _) hsum hR
  push_cast at this
  linarith

omit hε0 hε1 h in
/-- `n!` eventually beats `L · x^n` for any reals `L, x`. -/
lemma eventually_factorial_gt (L x : ℝ) : ∀ᶠ n : ℕ in atTop, L * x ^ n < (n ! : ℝ) := by
  have hL : 0 < |L| + 1 := by positivity
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop (|x|)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (|L| + 1) by positivity))
  filter_upwards [ht] with n hn
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_iff₀ hf] at hn
  have h1 : L * x ^ n ≤ |L| * |x| ^ n := by
    calc L * x ^ n ≤ |L * x ^ n| := le_abs_self _
      _ = |L| * |x| ^ n := by rw [abs_mul, abs_pow]
  have h2 : (|L| + 1) * |x| ^ n < n ! := by
    have := mul_lt_mul_of_pos_left hn hL
    calc (|L| + 1) * |x| ^ n < (|L| + 1) * (1 / (|L| + 1) * n !) := this
      _ = n ! := by field_simp
  nlinarith [pow_nonneg (abs_nonneg x) n]

omit hε0 hε1 h in
lemma rad_fact_bound {n m c : ℕ} (hm0 : m ≠ 0) (hm : m.Powerful) (hmc : m ≤ c)
    (hrad : naturalRadical (n ! * m) ≤ 4 ^ n * naturalRadical m) :
    (naturalRadical (n ! * m) : ℝ) ^ 2 ≤ ((16 ^ n : ℕ) : ℝ) * (c : ℝ) := by
  have h1 := rad_sq_le_of_powerful hm0 hm
  have : naturalRadical (n ! * m) ^ 2 ≤ 16 ^ n * c := by
    calc _ ≤ (4 ^ n * naturalRadical m) ^ 2 := Nat.pow_le_pow_left hrad 2
      _ = 16 ^ n * naturalRadical m ^ 2 := by
          rw [mul_pow, ← pow_mul, show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm n 2]
      _ ≤ 16 ^ n * c := Nat.mul_le_mul_left _ (h1.trans hmc)
  exact_mod_cast this

omit hε0 hε1 h in
lemma pow16_rpow (n : ℕ) (t : ℝ) : (((16 ^ n : ℕ) : ℕ) : ℝ) ^ t = ((16 : ℝ) ^ t) ^ n := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

theorem factorial_add_one : Erdos936.EventuallyNotPowerful (·! + 1) := by
  filter_upwards [eventually_factorial_gt (K ^ (2 / (1 - ε)))
    ((16 : ℝ) ^ ((1 + ε) / (1 - ε)))] with n hn
  intro hpow
  have hrad : naturalRadical (n ! * (n ! + 1)) ≤ 4 ^ n * naturalRadical (n ! + 1) :=
    (rad_mul_le _ _).trans (Nat.mul_le_mul_right _ (rad_factorial_le n))
  have hR := rad_fact_bound (by omega) hpow le_rfl hrad
  rw [show n ! * (n ! + 1) = n ! * 1 * (n ! + 1) by ring] at hR
  have := bound_of_abc hε0 hε1 h (Nat.factorial_pos n) one_pos (Nat.coprime_one_right _) rfl hR
  rw [pow16_rpow] at this
  push_cast at this
  linarith

theorem factorial_sub_one : Erdos936.EventuallyNotPowerful (·! - 1) := by
  filter_upwards [eventually_factorial_gt (K ^ (2 / (1 - ε)))
    ((16 : ℝ) ^ ((1 + ε) / (1 - ε))), eventually_ge_atTop 3] with n hn hn3
  intro hpow
  have hf : 2 ≤ n ! := by
    calc 2 = 2 ! := rfl
      _ ≤ n ! := Nat.factorial_le (by omega)
  have ha0 : (n !) - 1 ≠ 0 := by omega
  have hsum : (n !) - 1 + 1 = n ! := by omega
  have hrad : naturalRadical (n ! * ((n !) - 1)) ≤ 4 ^ n * naturalRadical ((n !) - 1) :=
    (rad_mul_le _ _).trans (Nat.mul_le_mul_right _ (rad_factorial_le n))
  have hR := rad_fact_bound ha0 hpow (Nat.sub_le _ _) hrad
  rw [show (n !) * ((n !) - 1) = ((n !) - 1) * 1 * (n !) by ring] at hR
  have := bound_of_abc hε0 hε1 h (by omega) one_pos (Nat.coprime_one_right _) hsum hR
  rw [pow16_rpow] at this
  linarith

end variants

/-- **Weak abc implies all four variants of Erdős 936.** -/
theorem erdos_936_of_weakAbc (h : WeakAbc) :
    Erdos936.EventuallyNotPowerful (2 ^ · + 1) ∧ Erdos936.EventuallyNotPowerful (2 ^ · - 1) ∧
    Erdos936.EventuallyNotPowerful (·! + 1) ∧ Erdos936.EventuallyNotPowerful (·! - 1) := by
  obtain ⟨ε, K, h0, h1, h⟩ := h
  exact ⟨two_pow_add_one h0 h1 h, two_pow_sub_one h0 h1 h, factorial_add_one h0 h1 h,
    factorial_sub_one h0 h1 h⟩

/-- **Alpöge's stated abc inequality over ℚ implies all four variants of Erdős 936.** -/
theorem erdos_936_of_alpoge (h : AbcInequalityRationals.Statement) :
    Erdos936.EventuallyNotPowerful (2 ^ · + 1) ∧ Erdos936.EventuallyNotPowerful (2 ^ · - 1) ∧
    Erdos936.EventuallyNotPowerful (·! + 1) ∧ Erdos936.EventuallyNotPowerful (·! - 1) :=
  erdos_936_of_weakAbc (weakAbc_of_abcInequality h)

end AbcBridge

namespace AbcBridge

/-! ## The reverse bridge: Erdős 936 for `2^n - 1` is at least as hard as
infinitely many non-Wieferich primes. -/

/-- If `p` is an odd Wieferich prime dividing `2^m - 1`, then `p^2` divides `2^m - 1`. -/
lemma sq_dvd_of_wieferich {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (_hm : 0 < m)
    (hw : IsWieferichPrime p) (hdvd : p ∣ 2 ^ m - 1) : p ^ 2 ∣ 2 ^ m - 1 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hnd2 : ∀ k, ¬ p ∣ 2 ^ k := fun k h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hferm : p ∣ 2 ^ (p - 1) - 1 := (dvd_pow_self p two_ne_zero).trans hw.sq_dvd_pow_sub_one
  have e1 := Nat.emultiplicity_pow_sub_pow hp hodd (x := 2 ^ m) (y := 1) hdvd (hnd2 m) (p - 1)
  have e2 := Nat.emultiplicity_pow_sub_pow hp hodd (x := 2 ^ (p - 1)) (y := 1) hferm
    (hnd2 _) m
  have hz : emultiplicity p (p - 1) = 0 :=
    emultiplicity_eq_zero.mpr (Nat.not_dvd_of_pos_of_lt hp1 (by omega))
  have hcomm : (2 ^ m) ^ (p - 1) = (2 ^ (p - 1)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [one_pow, hz, add_zero, hcomm] at e1
  rw [one_pow, e1] at e2
  have hw2 : ((2 : ℕ) : ℕ∞) ≤ emultiplicity p (2 ^ (p - 1) - 1) :=
    pow_dvd_iff_le_emultiplicity.mp hw.sq_dvd_pow_sub_one
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [e2]
  exact hw2.trans le_self_add

/-- If `p` is an odd prime then `p^2 ∣ 2^m - 1` whenever `p (p - 1) ∣ m` (Euler). -/
lemma sq_dvd_of_totient_dvd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p * (p - 1) ∣ m) :
    p ^ 2 ∣ 2 ^ m - 1 := by
  have hcop : Nat.Coprime 2 (p ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have ht : φ (p ^ 2) = p * (p - 1) := by simpa using Nat.totient_prime_pow_succ hp 1
  have he := Nat.ModEq.pow_totient hcop
  rw [ht] at he
  have h1 : p ^ 2 ∣ 2 ^ (p * (p - 1)) - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp he.symm
  exact h1.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdiv)

/-- **Erdős 936 for `2^n - 1` implies that infinitely many primes are not Wieferich.**
So the `2^n - 1` variant cannot be proved without settling that open problem. -/
theorem infinitelyManyNonWieferich_of_erdos936
    (h : Erdos936.EventuallyNotPowerful (2 ^ · - 1)) : InfinitelyManyNonWieferich := by
  by_contra hfin
  rw [InfinitelyManyNonWieferich, Set.not_infinite] at hfin
  set S := hfin.toFinset with hSdef
  set N := ∏ q ∈ S, q * (q - 1) with hNdef
  have hN : 0 < N := Finset.prod_pos fun q hq => by
    have := ((hfin.mem_toFinset).mp hq).1.two_le
    exact Nat.mul_pos (by omega) (by omega)
  have key : ∀ k, 0 < k → (2 ^ (k * N) - 1).Powerful := by
    intro k hk p hp
    have hm : 0 < k * N := Nat.mul_pos hk hN
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨j, hj⟩ : ∃ j, k * N = j + 1 := ⟨k * N - 1, by omega⟩
      rw [hj, pow_succ] at hpd
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    by_cases hS : p ∈ S
    · apply sq_dvd_of_totient_dvd hpp hp2
      exact (Finset.dvd_prod_of_mem _ hS).trans (Dvd.intro_left k rfl)
    · have hw : IsWieferichPrime p := by
        by_contra hw
        exact hS ((hfin.mem_toFinset).mpr ⟨hpp, hw⟩)
      exact sq_dvd_of_wieferich hpp hp2 hm hw hpd
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp h
  exact hn0 ((n0 + 1) * N) (by nlinarith) (key (n0 + 1) (by omega))

/-- Corollary (a weak-abc form of Silverman's theorem): abc below exponent two already gives
infinitely many non-Wieferich primes. -/
theorem infinitelyManyNonWieferich_of_weakAbc (h : WeakAbc) : InfinitelyManyNonWieferich :=
  infinitelyManyNonWieferich_of_erdos936 (erdos_936_of_weakAbc h).2.1

/-- **Erdős 936 for `2^n + 1` also implies that infinitely many primes are not Wieferich.** -/
theorem infinitelyManyNonWieferich_of_erdos936_add
    (h : Erdos936.EventuallyNotPowerful (2 ^ · + 1)) : InfinitelyManyNonWieferich := by
  by_contra hfin
  rw [InfinitelyManyNonWieferich, Set.not_infinite] at hfin
  set S := hfin.toFinset with hSdef
  set N := ∏ q ∈ S, q * (q - 1) with hNdef
  have hN : 0 < N := Finset.prod_pos fun q hq => by
    have := ((hfin.mem_toFinset).mp hq).1.two_le
    exact Nat.mul_pos (by omega) (by omega)
  have key : ∀ k, 0 < k → (2 ^ (k * N) + 1).Powerful := by
    intro k hk p hp
    have hm : 0 < k * N := Nat.mul_pos hk hN
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    have h1 : 1 ≤ 2 ^ (k * N) := Nat.one_le_two_pow
    have hnot : ¬ p ∣ 2 ^ (k * N) - 1 := by
      intro h'
      have h2 : p ∣ 2 ^ (k * N) + 1 - (2 ^ (k * N) - 1) := Nat.dvd_sub hpd h'
      rw [show 2 ^ (k * N) + 1 - (2 ^ (k * N) - 1) = 2 by omega] at h2
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2
      subst hp2
      obtain ⟨j, hj⟩ : ∃ j, k * N = j + 1 := ⟨k * N - 1, by omega⟩
      rw [hj, pow_succ] at hpd
      omega
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨j, hj⟩ : ∃ j, k * N = j + 1 := ⟨k * N - 1, by omega⟩
      rw [hj, pow_succ] at hpd
      omega
    by_cases hS : p ∈ S
    · exfalso; apply hnot
      exact (dvd_pow_self p two_ne_zero).trans (sq_dvd_of_totient_dvd hpp hp2
        ((Finset.dvd_prod_of_mem _ hS).trans (Dvd.intro_left k rfl)))
    · have hw : IsWieferichPrime p := by
        by_contra hw
        exact hS ((hfin.mem_toFinset).mpr ⟨hpp, hw⟩)
      have hfac : 2 ^ (2 * (k * N)) - 1 = (2 ^ (k * N) - 1) * (2 ^ (k * N) + 1) := by
        rw [mul_comm 2, pow_mul, sq, show (1 : ℕ) = 1 * 1 from rfl,
          Nat.mul_self_sub_mul_self_eq, mul_comm]
      have hd2 : p ∣ 2 ^ (2 * (k * N)) - 1 := by
        rw [hfac]; exact dvd_mul_of_dvd_right hpd _
      have hsq := sq_dvd_of_wieferich hpp hp2 (by omega) hw hd2
      rw [hfac] at hsq
      have hcop : Nat.Coprime (p ^ 2) (2 ^ (k * N) - 1) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnot)
      exact hcop.dvd_of_dvd_mul_left hsq
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp h
  exact hn0 ((n0 + 1) * N) (by nlinarith) (key (n0 + 1) (by omega))

end AbcBridge

#print axioms AbcBridge.erdos_936_of_weakAbc
#print axioms AbcBridge.erdos_936_of_alpoge
#print axioms AbcBridge.infinitelyManyNonWieferich_of_erdos936
#print axioms AbcBridge.infinitelyManyNonWieferich_of_weakAbc
#print axioms AbcBridge.infinitelyManyNonWieferich_of_erdos936_add

/-! ## Per-problem localized sufficient hypotheses

Each Erdős 936 variant uses only one abc triple per `n`. `AbcAlong a b` assumes abc
(with one exponent below two and one constant) only along the triples
`(a n, b n, a n + b n)`, and only for large `n`. `SqRadGrowth s` says the radical of
`s n` eventually exceeds its square root. The chain proved below is

`WeakAbc → AbcAlong (problem triple) → SqRadGrowth (sequence) → Erdős 936 variant`,

and for `2^n - 1` the chain continues to infinitely many non-Wieferich primes. -/

namespace AbcBridge

open AbcInequalityRationals.AbcStatement

/-- abc assumed only along the triples `(a n, b n, a n + b n)`, for large `n`, with a single
exponent `1 + ε < 2` and a single constant `K`. -/
def AbcAlong (a b : ℕ → ℕ) : Prop :=
  ∃ ε K : ℝ, 0 ≤ ε ∧ ε < 1 ∧ ∀ᶠ n in atTop, 0 < a n → 0 < b n → (a n).Coprime (b n) →
    ((a n + b n : ℕ) : ℝ) ≤ K * (naturalRadical (a n * b n * (a n + b n)) : ℝ) ^ (1 + ε)

/-- Square-radical growth: eventually `s n ≠ 0` and `s n < rad(s n)^2`. -/
def SqRadGrowth (s : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, s n ≠ 0 ∧ s n < naturalRadical (s n) ^ 2

theorem abcAlong_of_weakAbc (a b : ℕ → ℕ) (h : WeakAbc) : AbcAlong a b := by
  obtain ⟨ε, K, h0, h1, h⟩ := h
  exact ⟨ε, K, h0, h1, Filter.Eventually.of_forall fun n ha hb hab => h _ _ _ ha hb hab rfl⟩

theorem eventuallyNotPowerful_of_sqRadGrowth {s : ℕ → ℕ} (h : SqRadGrowth s) :
    Erdos936.EventuallyNotPowerful s := by
  filter_upwards [h] with n hn hpow
  exact absurd (rad_sq_le_of_powerful hn.1 hpow) (not_le.mpr hn.2)

theorem sqRadGrowth_two_pow_add_one (h : AbcAlong (2 ^ ·) (fun _ => 1)) :
    SqRadGrowth (2 ^ · + 1) := by
  obtain ⟨ε, K, hε0, hε1, hev⟩ := h
  filter_upwards [hev, eventually_two_pow_gt
    (K ^ (2 / (1 - ε)) * ((4 : ℕ) : ℝ) ^ ((1 + ε) / (1 - ε)))] with n habc hn
  refine ⟨Nat.succ_ne_zero _, ?_⟩
  by_contra hle
  push Not at hle
  have hr : naturalRadical (2 ^ n * 1 * (2 ^ n + 1)) ≤ 2 * naturalRadical (2 ^ n + 1) := by
    calc naturalRadical (2 ^ n * 1 * (2 ^ n + 1))
        ≤ naturalRadical (2 ^ n * 1) * naturalRadical (2 ^ n + 1) := rad_mul_le _ _
      _ ≤ 2 * naturalRadical (2 ^ n + 1) := by
          rw [mul_one]; exact Nat.mul_le_mul_right _ (rad_two_pow_le n)
  have hR : (naturalRadical (2 ^ n * 1 * (2 ^ n + 1)) : ℝ) ^ 2 ≤
      ((4 : ℕ) : ℝ) * ((2 ^ n + 1 : ℕ) : ℝ) := by
    have : naturalRadical (2 ^ n * 1 * (2 ^ n + 1)) ^ 2 ≤ 4 * (2 ^ n + 1) := by
      calc _ ≤ (2 * naturalRadical (2 ^ n + 1)) ^ 2 := Nat.pow_le_pow_left hr 2
        _ = 4 * naturalRadical (2 ^ n + 1) ^ 2 := by ring
        _ ≤ 4 * (2 ^ n + 1) := Nat.mul_le_mul_left _ hle
    exact_mod_cast this
  have hineq := habc (by positivity) one_pos (Nat.coprime_one_right _)
  have := core hε0 hε1 (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hineq hR
  push_cast at this
  linarith

theorem sqRadGrowth_two_pow_sub_one (h : AbcAlong (2 ^ · - 1) (fun _ => 1)) :
    SqRadGrowth (2 ^ · - 1) := by
  obtain ⟨ε, K, hε0, hε1, hev⟩ := h
  filter_upwards [hev, eventually_two_pow_gt
    (K ^ (2 / (1 - ε)) * ((4 : ℕ) : ℝ) ^ ((1 + ε) / (1 - ε))), eventually_ge_atTop 1]
    with n habc hn hn1
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
  have ha0 : 2 ^ n - 1 ≠ 0 := by omega
  have hsum : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  refine ⟨ha0, ?_⟩
  by_contra hle
  push Not at hle
  have hr : naturalRadical ((2 ^ n - 1) * 1 * 2 ^ n) ≤ naturalRadical (2 ^ n - 1) * 2 := by
    calc naturalRadical ((2 ^ n - 1) * 1 * 2 ^ n)
        ≤ naturalRadical ((2 ^ n - 1) * 1) * naturalRadical (2 ^ n) := rad_mul_le _ _
      _ ≤ naturalRadical (2 ^ n - 1) * 2 := by
          rw [mul_one]; exact Nat.mul_le_mul_left _ (rad_two_pow_le n)
  have hR : (naturalRadical ((2 ^ n - 1) * 1 * (2 ^ n - 1 + 1)) : ℝ) ^ 2 ≤
      ((4 : ℕ) : ℝ) * ((2 ^ n - 1 + 1 : ℕ) : ℝ) := by
    rw [hsum]
    have : naturalRadical ((2 ^ n - 1) * 1 * 2 ^ n) ^ 2 ≤ 4 * 2 ^ n := by
      calc _ ≤ (naturalRadical (2 ^ n - 1) * 2) ^ 2 := Nat.pow_le_pow_left hr 2
        _ = 4 * naturalRadical (2 ^ n - 1) ^ 2 := by ring
        _ ≤ 4 * (2 ^ n - 1) := Nat.mul_le_mul_left _ hle
        _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast this
  have hineq := habc (by omega) one_pos (Nat.coprime_one_right _)
  have := core hε0 hε1 (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hineq hR
  rw [hsum] at this
  push_cast at this
  linarith

/-- Square-radical bound for a factorial triple: if `rad(m)^2 ≤ m ≤ c`, then
`rad(n! · m)^2 ≤ 16^n · c`. -/
lemma rad_fact_bound' {n m c : ℕ} (hle : naturalRadical m ^ 2 ≤ m) (hmc : m ≤ c)
    (hrad : naturalRadical (n ! * m) ≤ 4 ^ n * naturalRadical m) :
    (naturalRadical (n ! * m) : ℝ) ^ 2 ≤ ((16 ^ n : ℕ) : ℝ) * (c : ℝ) := by
  have : naturalRadical (n ! * m) ^ 2 ≤ 16 ^ n * c := by
    calc _ ≤ (4 ^ n * naturalRadical m) ^ 2 := Nat.pow_le_pow_left hrad 2
      _ = 16 ^ n * naturalRadical m ^ 2 := by
          rw [mul_pow, ← pow_mul, show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm n 2]
      _ ≤ 16 ^ n * c := Nat.mul_le_mul_left _ (hle.trans hmc)
  exact_mod_cast this

theorem sqRadGrowth_factorial_add_one (h : AbcAlong (·!) (fun _ => 1)) :
    SqRadGrowth (·! + 1) := by
  obtain ⟨ε, K, hε0, hε1, hev⟩ := h
  filter_upwards [hev, eventually_factorial_gt (K ^ (2 / (1 - ε)))
    ((16 : ℝ) ^ ((1 + ε) / (1 - ε)))] with n habc hn
  refine ⟨Nat.succ_ne_zero _, ?_⟩
  by_contra hle
  push Not at hle
  have hrad : naturalRadical (n ! * (n ! + 1)) ≤ 4 ^ n * naturalRadical (n ! + 1) :=
    (rad_mul_le _ _).trans (Nat.mul_le_mul_right _ (rad_factorial_le n))
  have hR := rad_fact_bound' hle le_rfl hrad
  rw [show n ! * (n ! + 1) = n ! * 1 * (n ! + 1) by ring] at hR
  have hineq := habc (Nat.factorial_pos n) one_pos (Nat.coprime_one_right _)
  have := core hε0 hε1 (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hineq hR
  rw [pow16_rpow] at this
  push_cast at this
  linarith

theorem sqRadGrowth_factorial_sub_one (h : AbcAlong (·! - 1) (fun _ => 1)) :
    SqRadGrowth (·! - 1) := by
  obtain ⟨ε, K, hε0, hε1, hev⟩ := h
  filter_upwards [hev, eventually_factorial_gt (K ^ (2 / (1 - ε)))
    ((16 : ℝ) ^ ((1 + ε) / (1 - ε))), eventually_ge_atTop 3] with n habc hn hn3
  have hf : 2 ≤ n ! := by
    calc 2 = 2 ! := rfl
      _ ≤ n ! := Nat.factorial_le (by omega)
  have ha0 : (n !) - 1 ≠ 0 := by omega
  have hsum : (n !) - 1 + 1 = n ! := by omega
  refine ⟨ha0, ?_⟩
  by_contra hle
  push Not at hle
  have hrad : naturalRadical (n ! * ((n !) - 1)) ≤ 4 ^ n * naturalRadical ((n !) - 1) :=
    (rad_mul_le _ _).trans (Nat.mul_le_mul_right _ (rad_factorial_le n))
  have hR := rad_fact_bound' hle (Nat.sub_le _ _) hrad
  rw [show (n !) * ((n !) - 1) = ((n !) - 1) * 1 * ((n !) - 1 + 1) by rw [hsum]; ring,
    ← hsum] at hR
  have hineq := habc (by omega) one_pos (Nat.coprime_one_right _)
  have := core hε0 hε1 (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hineq hR
  rw [pow16_rpow, hsum] at this
  linarith

/-- The four per-problem bridges, each from abc along its own triples only. -/
theorem erdos_936_of_abcAlong :
    (AbcAlong (2 ^ ·) (fun _ => 1) → Erdos936.EventuallyNotPowerful (2 ^ · + 1)) ∧
    (AbcAlong (2 ^ · - 1) (fun _ => 1) → Erdos936.EventuallyNotPowerful (2 ^ · - 1)) ∧
    (AbcAlong (·!) (fun _ => 1) → Erdos936.EventuallyNotPowerful (·! + 1)) ∧
    (AbcAlong (·! - 1) (fun _ => 1) → Erdos936.EventuallyNotPowerful (·! - 1)) :=
  ⟨fun h => eventuallyNotPowerful_of_sqRadGrowth (sqRadGrowth_two_pow_add_one h),
   fun h => eventuallyNotPowerful_of_sqRadGrowth (sqRadGrowth_two_pow_sub_one h),
   fun h => eventuallyNotPowerful_of_sqRadGrowth (sqRadGrowth_factorial_add_one h),
   fun h => eventuallyNotPowerful_of_sqRadGrowth (sqRadGrowth_factorial_sub_one h)⟩

/-- abc along the Mersenne triples `(2^n - 1, 1, 2^n)` alone gives infinitely many
non-Wieferich primes (Silverman's 1988 argument uses the same triples). -/
theorem infinitelyManyNonWieferich_of_abcAlong_mersenne
    (h : AbcAlong (2 ^ · - 1) (fun _ => 1)) : InfinitelyManyNonWieferich :=
  infinitelyManyNonWieferich_of_erdos936
    (eventuallyNotPowerful_of_sqRadGrowth (sqRadGrowth_two_pow_sub_one h))

/-- Likewise from square-radical growth of `2^n - 1` alone. -/
theorem infinitelyManyNonWieferich_of_sqRadGrowth_mersenne
    (h : SqRadGrowth (2 ^ · - 1)) : InfinitelyManyNonWieferich :=
  infinitelyManyNonWieferich_of_erdos936 (eventuallyNotPowerful_of_sqRadGrowth h)

end AbcBridge

#print axioms AbcBridge.erdos_936_of_abcAlong
#print axioms AbcBridge.abcAlong_of_weakAbc
#print axioms AbcBridge.infinitelyManyNonWieferich_of_abcAlong_mersenne
#print axioms AbcBridge.infinitelyManyNonWieferich_of_sqRadGrowth_mersenne
