import ForcedExponentClosure
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Cubic Wieferich obstruction at prime-power layers

Separate the layer Phi_(p^(j+1))(2) from the old Mersenne factors.
All its prime divisors have order p^(j+1), hence exceed p^(j+1).
The nonsquare-to-cubic transfer is unconditional. The general nonsquare
input is kept explicit, not supplied by an axiom. Direct square-gap proofs
below cover p = 2, 3, 5 for every layer.
-/

namespace Erdos936.CubicPrimePowerLayers

open Erdos936.ForcedExponentClosure
open scoped BigOperators

def geom (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + a * geom a k

def layer (p j : ℕ) : ℕ := geom (2 ^ (p ^ j)) p

theorem geom_factor (a k : ℕ) (ha : 1 ≤ a) :
    (a - 1) * geom a k + 1 = a ^ k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    calc
      (a - 1) * geom a (k + 1) + 1 =
          (a - 1) + a * ((a - 1) * geom a k) + 1 := by
            simp only [geom, mul_add, mul_one]
            rw [mul_left_comm (a - 1) a]
      _ = a * ((a - 1) * geom a k + 1) := by
            rw [mul_add, mul_one]
            omega
      _ = a ^ (k + 1) := by rw [ih, pow_succ, mul_comm]

theorem layer_factor (p j : ℕ) :
    2 ^ (p ^ (j + 1)) - 1 = (2 ^ (p ^ j) - 1) * layer p j := by
  have h := geom_factor (2 ^ (p ^ j)) p (Nat.one_le_two_pow)
  rw [pow_succ p j, pow_mul]
  unfold layer
  omega

theorem layer_dvd (p j : ℕ) : layer p j ∣ 2 ^ (p ^ (j + 1)) - 1 := by
  rw [layer_factor]
  exact dvd_mul_left _ _

theorem layer_pos {p j : ℕ} (hp : p.Prime) : 0 < layer p j := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  unfold layer
  rw [hk, geom]
  omega

theorem geom_modEq {a q : ℕ} (h : a ≡ 1 [MOD q]) (k : ℕ) :
    geom a k ≡ k [MOD q] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [geom, one_mul, Nat.succ_eq_add_one, add_comm] using (h.mul ih).add_left 1

/-- Exact isolation of a primitive layer; no Bang--Zsigmondy hypothesis. -/
theorem layer_prime_order {p j q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqd : q ∣ layer p j) :
    (¬ q ∣ 2 ^ (p ^ j) - 1) ∧ p ^ (j + 1) ∣ q - 1 := by
  have hbig := hqd.trans (layer_dvd p j)
  have hqp := LargestPrimeDescent.prime_factor_gt_base hp hq hbig
  have hnot : ¬ q ∣ 2 ^ (p ^ j) - 1 := by
    intro hd
    have he : 2 ^ (p ^ j) ≡ 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hd).symm
    have hgeom : layer p j ≡ p [MOD q] := geom_modEq he p
    have hqdp : q ∣ p := Nat.modEq_zero_iff_dvd.mp
      (hgeom.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqd))
    exact (not_le_of_gt hqp) (Nat.le_of_dvd hp.pos hqdp)
  refine ⟨hnot, ?_⟩
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hcop : (2 : ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hf : q ∣ 2 ^ (q - 1) - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hcop).symm
  let g := Nat.gcd (p ^ (j + 1)) (q - 1)
  have hg : q ∣ 2 ^ g - 1 := by
    simpa only [g, Nat.pow_sub_one_gcd_pow_sub_one] using Nat.dvd_gcd hbig hf
  have hgnot : ¬ g ∣ p ^ j := by
    intro hd
    exact hnot (hg.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd))
  have hge : g = p ^ (j + 1) :=
    Nat.eq_prime_pow_of_dvd_least_prime_pow hp hgnot (Nat.gcd_dvd_left _ _)
  rw [← hge]
  exact Nat.gcd_dvd_right _ _

theorem layer_prime_gt_power {p j q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqd : q ∣ layer p j) : p ^ (j + 1) < q := by
  have h := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega)
    (layer_prime_order hp hq hqd).2
  omega

/-- Every positive nonsquare powerful integer has a cubed prime divisor. -/
theorem cube_of_powerful_nonsquare {m : ℕ} (hm : m ≠ 0)
    (hp : m.Powerful) (hs : ¬ IsSquare m) :
    ∃ q : ℕ, q.Prime ∧ q ^ 3 ∣ m := by
  classical
  by_contra! h
  apply hs
  refine ⟨∏ q ∈ m.primeFactors, q, ?_⟩
  calc
    m = ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ q ∈ m.primeFactors, q ^ (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have h2 := (hqp.pow_dvd_iff_le_factorization hm).mp (hp q hq)
      have h3 : ¬ 3 ≤ m.factorization q :=
        fun hh => h q hqp ((hqp.pow_dvd_iff_le_factorization hm).mpr hh)
      rw [show m.factorization q = 2 by omega]
    _ = (∏ q ∈ m.primeFactors, q) * (∏ q ∈ m.primeFactors, q) := by
      rw [Finset.prod_pow, pow_two]

private theorem mersenne_ne_zero {n : ℕ} (hn : n ≠ 0) :
    2 ^ n - 1 ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  have h : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  omega

/-- If the chosen power dominates all primes of n, its primitive layer is
powerful whenever M_n is powerful. In particular this applies at the
largest prime-power factor of n. -/
theorem layer_powerful {p j n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ (j + 1) ∣ n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p ^ (j + 1))
    (hpow : (2 ^ n - 1).Powerful) :
    (layer p j).Powerful := by
  intro q hq
  obtain ⟨hqP, hqL, _⟩ := Nat.mem_primeFactors.mp hq
  have hlarge := layer_prime_gt_power hp hqP hqL
  have hqn : ¬ q ∣ n := fun h => (not_le_of_gt hlarge) (hmax q hqP h)
  have hqd := hqL.trans (layer_dvd p j)
  have hqbig := hqd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
  have hs := hpow q (Nat.mem_primeFactors.mpr ⟨hqP, hqbig, mersenne_ne_zero hn⟩)
  obtain ⟨k, hk⟩ := hd
  have hqk : ¬ q ∣ k := by
    intro hh
    apply hqn
    rw [hk]
    exact dvd_mul_of_dvd_right hh _
  rw [hk] at hs
  have hsmall := LargestPrimeDescent.square_transport hqP (pow_ne_zero _ hp.ne_zero)
    hqd hqk hs
  rw [layer_factor] at hsmall
  exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hqP).mpr
    (layer_prime_order hp hqP hqL).1)).dvd_of_dvd_mul_left hsmall

/-- A nonsquare layer forces a cubic Wieferich prime beyond the whole
chosen prime power, not merely beyond its prime base. -/
theorem layer_cubic_wieferich {p j n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ (j + 1) ∣ n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p ^ (j + 1))
    (hpow : (2 ^ n - 1).Powerful) (hs : ¬ IsSquare (layer p j)) :
    ∃ q : ℕ, q.Prime ∧ p ^ (j + 1) ∣ q - 1 ∧
      q ^ 3 ∣ layer p j ∧ q ^ 3 ∣ 2 ^ (q - 1) - 1 := by
  obtain ⟨q, hq, hc⟩ := cube_of_powerful_nonsquare (layer_pos hp).ne'
    (layer_powerful hp hn hd hmax hpow) hs
  have hqL : q ∣ layer p j := (dvd_pow_self q (by decide : (3 : ℕ) ≠ 0)).trans hc
  have hgt := layer_prime_gt_power hp hq hqL
  have hnd : ¬ q ∣ p ^ (j + 1) := fun h =>
    (not_le_of_gt hgt) (Nat.le_of_dvd (pow_pos hp.pos _) h)
  have hqd := hqL.trans (layer_dvd p j)
  have hcube := pow_dvd_iff_le_emultiplicity.mp (hc.trans (layer_dvd p j))
  rw [valuation_eq hq (pow_ne_zero _ hp.ne_zero) hqd,
      emultiplicity_eq_zero.mpr hnd, add_zero] at hcube
  exact ⟨q, hq, (layer_prime_order hp hq hqL).2, hc,
    pow_dvd_iff_le_emultiplicity.mpr hcube⟩

theorem not_square_between {m x : ℕ} (h1 : x * x < m)
    (h2 : m < (x + 1) * (x + 1)) : ¬ IsSquare m := by
  rintro ⟨y, hy⟩
  by_cases h : y ≤ x
  · have H : y * y ≤ x * x := Nat.mul_le_mul h h
    omega
  · have h' : x + 1 ≤ y := by omega
    have H : (x + 1) * (x + 1) ≤ y * y := Nat.mul_le_mul h' h'
    omega

theorem layer_two_nonsquare (j : ℕ) : ¬ IsSquare (layer 2 j) := by
  cases j with
  | zero =>
    apply not_square_between (x := 1) <;> decide
  | succ j =>
    let x := 2 ^ (2 ^ j)
    have hx : 0 < x := by positivity
    have he : layer 2 (j + 1) = x * x + 1 := by
      unfold layer x
      rw [pow_succ (2 : ℕ) j, pow_mul, pow_two]
      simp [geom, add_comm]
    rw [he]
    apply not_square_between (x := x)
    · omega
    · nlinarith

theorem layer_three_nonsquare (j : ℕ) : ¬ IsSquare (layer 3 j) := by
  let x := 2 ^ (3 ^ j)
  have hx : 0 < x := by positivity
  have he : layer 3 j = x * x + x + 1 := by
    unfold layer x
    norm_num [geom]
    ring
  rw [he]
  apply not_square_between (x := x) <;> nlinarith

theorem layer_five_nonsquare (j : ℕ) : ¬ IsSquare (layer 5 j) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (5 : ℕ) ^ j = k + 1 :=
    ⟨5 ^ j - 1, by have : 0 < (5 : ℕ) ^ j := by positivity; omega⟩
  let x : ℕ := 2 ^ k
  have hx : 0 < x := by positivity
  have he : layer 5 j = 16*x^4 + 8*x^3 + 4*x^2 + 2*x + 1 := by
    unfold layer x
    rw [hk, pow_succ]
    norm_num [geom]
    ring
  rw [he]
  apply not_square_between (x := 4*x^2+x)
  · nlinarith [show 0 ≤ x ^ 2 by positivity]
  · nlinarith [show 0 < x ^ 2 by positivity]

/-- The square gap is localized to the actual prime divisors of n.
The conclusion controls every prime-power factor, not only the radical. -/
theorem largest_power_cubic {n : ℕ} (hn : 1 < n)
    (hpow : (2 ^ n - 1).Powerful)
    (hgap : ∀ p j : ℕ, p.Prime → p ∣ n → ¬ IsSquare (layer p j)) :
    ∃ q : ℕ, q.Prime ∧ q ^ 3 ∣ 2 ^ (q - 1) - 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p ^ n.factorization p < q := by
  classical
  have hn0 : n ≠ 0 := by omega
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  let s := n.primeFactors.image (fun p => p ^ n.factorization p)
  have hs : s.Nonempty := ⟨r ^ n.factorization r,
    Finset.mem_image.mpr ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrd, hn0⟩, rfl⟩⟩
  obtain ⟨p, hpm, hpmax⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpm
  have hv := hp.factorization_pos_of_dvd hn0 hpd
  let j := n.factorization p - 1
  have hj : j + 1 = n.factorization p := by dsimp [j]; omega
  have hdiv : p ^ (j + 1) ∣ n := by
    rw [hj]
    exact (hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hmax : ∀ t : ℕ, t.Prime → t ∣ n → t ^ n.factorization t ≤ p ^ (j + 1) := by
    intro t ht htd
    have htmem : t ^ n.factorization t ∈ s :=
      Finset.mem_image.mpr ⟨t, Nat.mem_primeFactors.mpr ⟨ht, htd, hn0⟩, rfl⟩
    rw [hj, hpmax]
    exact Finset.le_max' s _ htmem
  have hmaxprime : ∀ t : ℕ, t.Prime → t ∣ n → t ≤ p ^ (j + 1) := by
    intro t ht htd
    have htpos := ht.factorization_pos_of_dvd hn0 htd
    calc
      t = t ^ (1 : ℕ) := by simp
      _ ≤ t ^ n.factorization t := Nat.pow_le_pow_right ht.pos htpos
      _ ≤ p ^ (j + 1) := hmax t ht htd
  obtain ⟨q, hq, hqord, _, hqc⟩ := layer_cubic_wieferich hp hn0 hdiv hmaxprime hpow
    (hgap p j hp hpd)
  have hqgt : p ^ (j + 1) < q := by
    have H := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) hqord
    omega
  exact ⟨q, hq, hqc, fun t ht htd => (hmax t ht htd).trans_lt hqgt⟩

/-- Fully discharged square-gap input on 5-smooth exponents. -/
theorem smooth_five_cubic {n : ℕ} (hn : 1 < n) (hpow : (2 ^ n - 1).Powerful)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5) :
    ∃ q : ℕ, q.Prime ∧ q ^ 3 ∣ 2 ^ (q - 1) - 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p ^ n.factorization p < q := by
  apply largest_power_cubic hn hpow
  intro p j hp hpd
  rcases hsmooth p hp hpd with rfl | rfl | rfl
  · exact layer_two_nonsquare j
  · exact layer_three_nonsquare j
  · exact layer_five_nonsquare j

/-- Explicit factorial bound given a bound on cubic Wieferich primes and
the localized nonsquare lemma. No classical unformalized theorem imported. -/
theorem exponent_dvd_factorial {B n : ℕ} (hn : n ≠ 0)
    (hpow : (2 ^ n - 1).Powerful)
    (hgap : ∀ p j : ℕ, p.Prime → p ∣ n → ¬ IsSquare (layer p j))
    (hB : ∀ q : ℕ, q.Prime → q ^ 3 ∣ 2 ^ (q - 1) - 1 → q ≤ B) :
    n ∣ B.factorial := by
  by_cases h1 : n = 1
  · simp [h1]
  obtain ⟨q, hq, hc, hmax⟩ := largest_power_cubic (by omega : 1 < n) hpow hgap
  apply (Nat.factorization_le_iff_dvd hn (Nat.factorial_pos B).ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n
    · exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_pos B).ne').mp
        (Nat.dvd_factorial (pow_pos hp.pos _) ((hmax p hp hd).le.trans (hB q hq hc)))
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

end Erdos936.CubicPrimePowerLayers

#print axioms Erdos936.CubicPrimePowerLayers.geom_factor
#print axioms Erdos936.CubicPrimePowerLayers.layer_factor
#print axioms Erdos936.CubicPrimePowerLayers.layer_prime_order
#print axioms Erdos936.CubicPrimePowerLayers.layer_prime_gt_power
#print axioms Erdos936.CubicPrimePowerLayers.cube_of_powerful_nonsquare
#print axioms Erdos936.CubicPrimePowerLayers.layer_powerful
#print axioms Erdos936.CubicPrimePowerLayers.layer_cubic_wieferich
#print axioms Erdos936.CubicPrimePowerLayers.not_square_between
#print axioms Erdos936.CubicPrimePowerLayers.layer_two_nonsquare
#print axioms Erdos936.CubicPrimePowerLayers.layer_three_nonsquare
#print axioms Erdos936.CubicPrimePowerLayers.layer_five_nonsquare
#print axioms Erdos936.CubicPrimePowerLayers.largest_power_cubic
#print axioms Erdos936.CubicPrimePowerLayers.smooth_five_cubic
#print axioms Erdos936.CubicPrimePowerLayers.exponent_dvd_factorial
