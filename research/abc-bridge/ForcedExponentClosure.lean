import LargestPrimeDescent
import OrderStrata
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.LucasLehmer

/-!
# Forced exponent closure for Erdős 936

The local non-Wieferich criterion is classical LTE, also in
https://www.erdosproblemaday.com/report/936 (July 2026).
Here it is used to build an exact least-fixed-point formulation for
powerful Mersenne exponents. No assumption about Wieferich distribution.
-/

namespace Erdos936.ForcedExponentClosure

private theorem mersenne_ne_zero {n : ℕ} (hn : n ≠ 0) :
    2 ^ n - 1 ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  have h : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  omega

private theorem prime_ne_two {q n : ℕ} (hn : n ≠ 0)
    (hd : q ∣ 2 ^ n - 1) : q ≠ 2 := by
  rintro rfl
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at hd
  have h : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  omega

/-- Exact local valuation formula, without introducing an order convention. -/
theorem valuation_eq {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hd : q ∣ 2 ^ n - 1) :
    emultiplicity q (2 ^ n - 1) =
      emultiplicity q (2 ^ (q - 1) - 1) + emultiplicity q n := by
  have hq2 := prime_ne_two hn hd
  have hodd := hq.odd_of_ne_two hq2
  have hnot : ∀ k : ℕ, ¬ q ∣ 2 ^ k := fun k h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have hcop : (2 : ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hf : q ∣ 2 ^ (q - 1) - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hcop).symm
  have hp : 0 < q - 1 := by have := hq.two_le; omega
  have hz : emultiplicity q (q - 1) = 0 :=
    emultiplicity_eq_zero.mpr (Nat.not_dvd_of_pos_of_lt hp (by omega))
  have e1 := Nat.emultiplicity_pow_sub_pow hq hodd
    (x := 2 ^ n) (y := 1) hd (hnot n) (q - 1)
  have e2 := Nat.emultiplicity_pow_sub_pow hq hodd
    (x := 2 ^ (q - 1)) (y := 1) hf (hnot _) n
  have hc : (2 ^ n) ^ (q - 1) = (2 ^ (q - 1)) ^ n := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [one_pow, hz, add_zero, hc] at e1
  rw [one_pow, e1] at e2
  exact e2

theorem square_iff_wieferich_or_dvd {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hd : q ∣ 2 ^ n - 1) :
    q ^ 2 ∣ 2 ^ n - 1 ↔ IsWieferichPrime q ∨ q ∣ n := by
  have hv := valuation_eq hq hn hd
  have hq2 := prime_ne_two hn hd
  have hcop : (2 : ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hf : q ∣ 2 ^ (q - 1) - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hcop).symm
  constructor
  · intro hs
    by_cases h : q ∣ n
    · exact Or.inr h
    · left
      refine ⟨hq, pow_dvd_iff_le_emultiplicity.mpr ?_⟩
      have H := pow_dvd_iff_le_emultiplicity.mp hs
      rw [hv, emultiplicity_eq_zero.mpr h, add_zero] at H
      exact H
  · rintro (hw | h)
    · exact AbcBridge.sq_dvd_of_wieferich hq hq2 (Nat.pos_of_ne_zero hn) hw hd
    · apply pow_dvd_iff_le_emultiplicity.mpr
      rw [hv]
      have h1 := pow_dvd_iff_le_emultiplicity.mp (show q ^ 1 ∣ 2 ^ (q - 1) - 1 by simpa using hf)
      have h2 := pow_dvd_iff_le_emultiplicity.mp (show q ^ 1 ∣ n by simpa using h)
      calc
        ((2 : ℕ) : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ _ := add_le_add h1 h2

/-- Pointwise criterion with no unproved hypotheses. -/
theorem powerful_iff_nonWieferich_dvd {n : ℕ} (hn : n ≠ 0) :
    (2 ^ n - 1).Powerful ↔
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ n - 1 → ¬ IsWieferichPrime q → q ∣ n := by
  constructor
  · intro h q hq hd hw
    exact ((square_iff_wieferich_or_dvd hq hn hd).mp
      (h q (Nat.mem_primeFactors.mpr ⟨hq, hd, mersenne_ne_zero hn⟩))).resolve_left hw
  · intro h q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    apply (square_iff_wieferich_or_dvd hp hn hd).mpr
    by_cases hw : IsWieferichPrime q
    · exact Or.inl hw
    · exact Or.inr (h q hp hd hw)

/-- The same criterion for the plus sign, using the doubled minus value. -/
theorem plus_powerful_iff_nonWieferich_dvd {n : ℕ} (hn : n ≠ 0) :
    (2 ^ n + 1).Powerful ↔
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ n + 1 → ¬ IsWieferichPrime q → q ∣ n := by
  constructor
  · intro h q hp hd hw
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ] at hd
      omega
    have hfac : 2 ^ (2 * n) - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
      rw [mul_comm 2, pow_mul, sq, show (1 : ℕ) = 1 * 1 from rfl,
        Nat.mul_self_sub_mul_self_eq, mul_comm]
    have hsq := h q (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.succ_ne_zero _⟩)
    have hd' : q ∣ 2 ^ (2 * n) - 1 := by
      rw [hfac]
      exact dvd_mul_of_dvd_right hd _
    have hs' : q ^ 2 ∣ 2 ^ (2 * n) - 1 := by
      rw [hfac]
      exact dvd_mul_of_dvd_right hsq _
    have hqn := ((square_iff_wieferich_or_dvd hp (Nat.mul_ne_zero (by decide) hn) hd').mp hs').resolve_left hw
    exact (hp.dvd_mul.mp hqn).resolve_left (fun h2 =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))
  · intro h q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hw : IsWieferichPrime q
    · exact OrderStrata.sq_dvd_plus_of_wieferich hp (Nat.pos_of_ne_zero hn) hw hd
    · exact OrderStrata.sq_dvd_plus_of_dvd_exponent hp (Nat.pos_of_ne_zero hn)
        (h q hp hd hw) hd

/-- Adjoin all non-Wieferich prime factors of the Mersenne value to n.
LCM (not multiplication) makes this monotone for divisibility. -/
noncomputable def step (n : ℕ) : ℕ := by
  classical
  exact (insert n ((2 ^ n - 1).primeFactors.filter (fun q => ¬ IsWieferichPrime q))).lcm id

theorem step_dvd_iff {n m : ℕ} (hn : n ≠ 0) :
    step n ∣ m ↔ n ∣ m ∧
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ n - 1 → ¬ IsWieferichPrime q → q ∣ m := by
  classical
  unfold step
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h
    refine ⟨h n (Finset.mem_insert_self _ _), ?_⟩
    intro q hp hd hw
    exact h q (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, mersenne_ne_zero hn⟩, hw⟩))
  · rintro ⟨h, H⟩ q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact h
    · obtain ⟨hm, hw⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hm
      exact H q hp hd hw

theorem self_dvd_step {n : ℕ} (hn : n ≠ 0) : n ∣ step n :=
  ((step_dvd_iff hn).mp dvd_rfl).1

theorem step_ne_zero {n : ℕ} (hn : n ≠ 0) : step n ≠ 0 := by
  classical
  unfold step
  rw [Finset.lcm_ne_zero_iff]
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hn
  · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

theorem step_mono {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (h : n ∣ m) :
    step n ∣ step m := by
  apply (step_dvd_iff hn).mpr
  refine ⟨h.trans (self_dvd_step hm), ?_⟩
  intro q hp hd hw
  exact ((step_dvd_iff hm).mp dvd_rfl).2 q hp
    (hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h)) hw

theorem powerful_iff_fixed {n : ℕ} (hn : n ≠ 0) :
    (2 ^ n - 1).Powerful ↔ step n = n := by
  rw [powerful_iff_nonWieferich_dvd hn]
  constructor
  · intro h
    exact Nat.dvd_antisymm ((step_dvd_iff hn).mpr ⟨dvd_rfl, h⟩) (self_dvd_step hn)
  · intro h
    exact ((step_dvd_iff hn).mp (show step n ∣ n by rw [h])).2

/-- Powerful exponents form a meet-subsemilattice for divisibility. -/
theorem powerful_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : (2 ^ a - 1).Powerful) (hB : (2 ^ b - 1).Powerful) :
    (2 ^ (Nat.gcd a b) - 1).Powerful := by
  have hg : Nat.gcd a b ≠ 0 := by
    intro hz
    have H := Nat.gcd_dvd_left a b
    rw [hz, zero_dvd_iff] at H
    exact ha H
  have h1 := step_mono hg ha (Nat.gcd_dvd_left a b)
  have h2 := step_mono hg hb (Nat.gcd_dvd_right a b)
  rw [(powerful_iff_fixed ha).mp hA] at h1
  rw [(powerful_iff_fixed hb).mp hB] at h2
  exact (powerful_iff_fixed hg).mpr
    (Nat.dvd_antisymm (Nat.dvd_gcd h1 h2) (self_dvd_step hg))

noncomputable def orbit (d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => step (orbit d k)

theorem orbit_ne_zero {d : ℕ} (hd : d ≠ 0) (k : ℕ) : orbit d k ≠ 0 := by
  induction k with
  | zero => exact hd
  | succ k ih => exact step_ne_zero ih

theorem seed_dvd_orbit {d : ℕ} (hd : d ≠ 0) (k : ℕ) : d ∣ orbit d k := by
  induction k with
  | zero => exact dvd_rfl
  | succ k ih => exact ih.trans (self_dvd_step (orbit_ne_zero hd k))

/-- The orbit never overshoots any powerful multiple of its seed. -/
theorem orbit_dvd_powerful {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0)
    (hdiv : d ∣ m) (hp : (2 ^ m - 1).Powerful) (k : ℕ) : orbit d k ∣ m := by
  induction k with
  | zero => exact hdiv
  | succ k ih =>
    have h := step_mono (orbit_ne_zero hd k) hm ih
    rw [(powerful_iff_fixed hm).mp hp] at h
    exact h

/-- Every nonstationary step at least doubles the current exponent. -/
theorem step_double_of_ne {n : ℕ} (hn : n ≠ 0) (h : step n ≠ n) :
    2 * n ≤ step n := by
  obtain ⟨t, ht⟩ := self_dvd_step hn
  have ht0 : t ≠ 0 := by
    intro hz
    exact step_ne_zero hn (by simp [ht, hz])
  have ht1 : t ≠ 1 := by
    intro hz
    exact h (by simp [ht, hz])
  rw [ht, mul_comm 2 n]
  exact Nat.mul_le_mul_left n (by omega)

theorem exponential_escape {d : ℕ} (hd : d ≠ 0)
    (h : ∀ k : ℕ, step (orbit d k) ≠ orbit d k) (k : ℕ) :
    2 ^ k * d ≤ orbit d k := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    change 2 ^ (k + 1) * d ≤ step (orbit d k)
    calc
      2 ^ (k + 1) * d = 2 * (2 ^ k * d) := by rw [pow_succ]; ring
      _ ≤ 2 * orbit d k := Nat.mul_le_mul_left _ ih
      _ ≤ _ := step_double_of_ne (orbit_ne_zero hd k) (h k)

/-- Termination iff a powerful positive multiple exists. -/
theorem exists_powerful_multiple_iff_stabilizes {d : ℕ} (hd : d ≠ 0) :
    (∃ m : ℕ, m ≠ 0 ∧ d ∣ m ∧ (2 ^ m - 1).Powerful) ↔
      ∃ k : ℕ, step (orbit d k) = orbit d k := by
  constructor
  · rintro ⟨m, hm, hdiv, hp⟩
    by_contra! h
    have hg := exponential_escape hd h m
    have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (orbit_dvd_powerful hd hm hdiv hp m)
    have h1 : 2 ^ m ≤ 2 ^ m * d := by
      simpa using Nat.mul_le_mul_left (2 ^ m) (show 1 ≤ d by omega)
    have ht := Nat.lt_two_pow_self (n := m)
    omega
  · rintro ⟨k, hk⟩
    exact ⟨orbit d k, orbit_ne_zero hd k, seed_dvd_orbit hd k,
      (powerful_iff_fixed (orbit_ne_zero hd k)).mpr hk⟩

/-- Any stationary orbit gives the least powerful multiple in the divisibility order. -/
theorem stationary_is_least {d : ℕ} (hd : d ≠ 0) {k : ℕ}
    (hk : step (orbit d k) = orbit d k) :
    d ∣ orbit d k ∧ (2 ^ orbit d k - 1).Powerful ∧
      ∀ m : ℕ, m ≠ 0 → d ∣ m → (2 ^ m - 1).Powerful → orbit d k ∣ m := by
  exact ⟨seed_dvd_orbit hd k, (powerful_iff_fixed (orbit_ne_zero hd k)).mpr hk,
    fun m hm hdiv hp => orbit_dvd_powerful hd hm hdiv hp k⟩

/-- Exact original eventual conjecture, not the stronger zero-exceptions conjecture.
Every sufficiently large positive seed must have an endlessly growing orbit. -/
theorem eventual_iff_large_seeds_escape :
    Erdos936.EventuallyNotPowerful (2 ^ · - 1) ↔
      ∃ B : ℕ, ∀ d : ℕ, B ≤ d → d ≠ 0 →
        ∀ k : ℕ, step (orbit d k) ≠ orbit d k := by
  rw [Erdos936.EventuallyNotPowerful, Filter.eventually_atTop]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro d hBd hd k hk
    have hp := (powerful_iff_fixed (orbit_ne_zero hd k)).mpr hk
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (orbit_ne_zero hd k)) (seed_dvd_orbit hd k)
    exact hB _ (hBd.trans hle) hp
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, ?_⟩
    intro n hn hp
    exact hB n (by omega) (by omega) 0 ((powerful_iff_fixed (by omega : n ≠ 0)).mp hp)

/-- A simple prime witness at a divisor forces a new exponent prime. -/
theorem simple_witness_forces {n d q : ℕ} (hn : n ≠ 0) (hd : d ≠ 0)
    (hdiv : d ∣ n) (hq : q.Prime) (hqd : q ∣ 2 ^ d - 1)
    (hs : ¬ q ^ 2 ∣ 2 ^ d - 1) (hp : (2 ^ n - 1).Powerful) : q ∣ n := by
  by_contra h
  obtain ⟨t, ht⟩ := hdiv
  have hqt : ¬ q ∣ t := by
    intro htq
    apply h
    rw [ht]
    exact dvd_mul_of_dvd_right htq d
  have hqn : q ∣ 2 ^ n - 1 :=
    hqd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (show d ∣ n from ⟨t, ht⟩))
  have hsq := hp q (Nat.mem_primeFactors.mpr ⟨hq, hqn, mersenne_ne_zero hn⟩)
  rw [ht] at hsq
  exact hs (LargestPrimeDescent.square_transport hq hd hqd hqt hsq)

/-- Prime Mersenne values are forced into powerful multiples. -/
theorem mersenne_prime_forces {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0)
    (hdiv : d ∣ n) (hq : (2 ^ d - 1).Prime)
    (hp : (2 ^ n - 1).Powerful) : 2 ^ d - 1 ∣ n := by
  apply simple_witness_forces hn hd hdiv hq dvd_rfl _ hp
  intro h
  have H := Nat.le_of_dvd hq.pos h
  have := hq.two_le
  nlinarith

-- Kernel-certified Lucas–Lehmer, not a probabilistic primality test.
theorem prime_m127 : (2 ^ (127 : ℕ) - 1).Prime := by
  exact lucas_lehmer_sufficiency 127 (by decide) (by norm_num)

/-- The forced chain 3 -> 7 -> 127 -> 2^127-1.
This excludes a huge initial interval for all powerful multiples of 3,
but does not prove that such multiples never exist. -/
theorem three_chain {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n)
    (hp : (2 ^ n - 1).Powerful) : 2 ^ (127 : ℕ) - 1 ∣ n := by
  have h7 : 7 ∣ n := mersenne_prime_forces hn (by decide : 3 ≠ 0) h3 (by decide) hp
  have h127 : 127 ∣ n := mersenne_prime_forces hn (by decide : 7 ≠ 0) h7 (by decide) hp
  exact mersenne_prime_forces hn (by decide : 127 ≠ 0) h127 prime_m127 hp

theorem even_chain {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hp : (2 ^ n - 1).Powerful) : 2 ^ (127 : ℕ) - 1 ∣ n := by
  have h3 : 3 ∣ n := mersenne_prime_forces hn (by decide : 2 ≠ 0) h2 (by decide) hp
  exact three_chain hn h3 hp

/-- Boundary: plus closure can actually have a nontrivial fixed point. -/
theorem plus_three_control : (2 ^ (3 : ℕ) + 1).Powerful := by
  intro q hq
  have h := (Nat.mem_primeFactors.mp hq).2.1
  have h' : q = 3 := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have h9 : q ∣ 3 ^ 2 := by simpa using h
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h9)
  subst q
  decide


/-- All divisors retaining the same prime support inherit powerfulness.
In particular one can strip multiplicities off the exponent. -/
theorem same_support_divisor {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0)
    (hdn : d ∣ n) (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ d)
    (hp : (2 ^ n - 1).Powerful) : (2 ^ d - 1).Powerful := by
  apply (powerful_iff_nonWieferich_dvd hd).mpr
  intro q hq hqd hw
  exact hs q hq ((powerful_iff_nonWieferich_dvd hn).mp hp q hq
    (hqd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdn)) hw)

def supportRad (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors, q

theorem supportRad_pos (n : ℕ) : 0 < supportRad n := by
  unfold supportRad
  exact Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

theorem supportRad_dvd {n : ℕ} (hn : n ≠ 0) : supportRad n ∣ n := by
  unfold supportRad
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  exact dvd_pow_self q
    ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hq)).ne'

theorem prime_dvd_supportRad {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hqn : q ∣ n) : q ∣ supportRad n :=
  Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩)

theorem radical_exponent_powerful {n : ℕ} (hn : n ≠ 0)
    (hp : (2 ^ n - 1).Powerful) : (2 ^ supportRad n - 1).Powerful :=
  same_support_divisor hn (supportRad_pos n).ne' (supportRad_dvd hn)
    (fun _ hq hqn => prime_dvd_supportRad hn hq hqn) hp

/-- A powerful exponent lies in a downward-closed set of exponent vectors
once the prime support is fixed. A coordinate ray retains all of that support. -/
theorem ray_descends {n r p k : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (hp : p.Prime) (hrn : r ∣ n) (hpk : p ^ k ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ r)
    (h : (2 ^ n - 1).Powerful) :
    (2 ^ Nat.lcm r (p ^ k) - 1).Powerful :=
  same_support_divisor hn (Nat.lcm_ne_zero hr (pow_ne_zero _ hp.ne_zero))
    (Nat.lcm_dvd hrn hpk)
    (fun q hq hqn => (hs q hq hqn).trans (Nat.dvd_lcm_left _ _)) h

/-- Exact two-lane criterion for the original eventual conjecture.

Lane one bounds prime-exponent exceptions. Lane two excludes infinite
one-coordinate rays on a fixed positive support. In the reverse direction
only r equal to the radical of a powerful exponent is needed. -/
theorem eventual_iff_prime_and_rays :
    Erdos936.EventuallyNotPowerful (2 ^ · - 1) ↔
    (∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → ¬ (2 ^ p - 1).Powerful) ∧
    (∀ r p : ℕ, r ≠ 0 → p.Prime → p ∣ r →
      ∃ k : ℕ, ¬ (2 ^ Nat.lcm r (p ^ k) - 1).Powerful) := by
  classical
  rw [Erdos936.EventuallyNotPowerful, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨⟨N, fun p _ hpN => hN p hpN⟩, ?_⟩
    intro r p hr hp _
    have hpow : (2 : ℕ) ^ N ≤ p ^ N := Nat.pow_le_pow_left hp.two_le _
    have hbig : N ≤ p ^ N := (Nat.lt_two_pow_self (n := N)).le.trans hpow
    have hpos := Nat.lcm_pos (Nat.pos_of_ne_zero hr) (pow_pos hp.pos N)
    exact ⟨N, hN _ (hbig.trans (Nat.le_of_dvd hpos (Nat.dvd_lcm_right _ _)))⟩
  · rintro ⟨⟨B, hB⟩, hRay⟩
    let badIndex (r p : ℕ) : ℕ :=
      if h : r ≠ 0 ∧ p.Prime ∧ p ∣ r then
        Classical.choose (hRay r p h.1 h.2.1 h.2.2) else 0
    have bad_spec (r p : ℕ) (hr : r ≠ 0) (hp : p.Prime) (hpr : p ∣ r) :
        ¬ (2 ^ Nat.lcm r (p ^ badIndex r p) - 1).Powerful := by
      simpa only [badIndex, dite_eq_left (show r ≠ 0 ∧ p.Prime ∧ p ∣ r from ⟨hr, hp, hpr⟩)]
        using Classical.choose_spec (hRay r p hr hp hpr)
    let R := primorial B
    let K := ∑ r ∈ Finset.range (R + 1), ∑ p ∈ Finset.range B, badIndex r p
    refine ⟨R ^ K + 2, ?_⟩
    intro n hn hpow
    have hn0 : n ≠ 0 := by omega
    obtain ⟨P, hP, hPd, hmax⟩ := LargestPrimeDescent.exists_largest_prime
      (show 1 < n by omega)
    have hPB : P < B := by
      by_contra! hge
      apply hB P hP hge
      simpa using LargestPrimeDescent.powerful_at_largest_prime_power
        (j := 1) hn0 hP (by simpa using hPd) hmax hpow
    have small (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : p < B :=
      (hmax p hp hpn).trans_lt hPB
    let r := supportRad n
    have hr : r ≠ 0 := (supportRad_pos n).ne'
    have hrd : r ∣ n := supportRad_dvd hn0
    have hrR : r ≤ R := by
      apply Nat.le_of_dvd (primorial_pos B)
      dsimp [r, R, supportRad]
      rw [primorial_eq_prod_primesLE, ← primeFactors_primorial]
      apply Finset.prod_dvd_prod_of_subset
      intro q hq
      obtain ⟨hp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
      exact Nat.mem_primeFactors.mpr
        ⟨hp, hp.dvd_primorial_iff.mpr (small q hp hqn).le, primorial_ne_zero B⟩
    have bound_exponent (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
        n.factorization p ≤ K := by
      have hpr : p ∣ r := prime_dvd_supportRad hn0 hp hpn
      have hpB : p ∈ Finset.range B := Finset.mem_range.mpr (small p hp hpn)
      have hrmem : r ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
      have h1 : badIndex r p ≤ ∑ q ∈ Finset.range B, badIndex r q :=
        Finset.single_le_sum (fun q _ => Nat.zero_le (badIndex r q)) hpB
      have h2 : (∑ q ∈ Finset.range B, badIndex r q) ≤ K :=
        Finset.single_le_sum
          (fun s _ => Nat.zero_le (∑ q ∈ Finset.range B, badIndex s q)) hrmem
      have hlt : n.factorization p < badIndex r p := by
        by_contra! hge
        exact bad_spec r p hr hp hpr
          (ray_descends hn0 hr hp hrd
            ((hp.pow_dvd_iff_le_factorization hn0).mpr hge)
            (fun _ hq hqn => prime_dvd_supportRad hn0 hq hqn) hpow)
      exact hlt.le.trans (h1.trans h2)
    have hbound : n ≤ R ^ K := calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn0
      _ ≤ ∏ p ∈ n.primeFactors, p ^ K := by
        apply Finset.prod_le_prod
        intro p hp
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
          (bound_exponent p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
      _ = r ^ K := by rw [Finset.prod_pow]; rfl
      _ ≤ R ^ K := Nat.pow_le_pow_left hrR _
    omega

end Erdos936.ForcedExponentClosure

#print axioms Erdos936.ForcedExponentClosure.valuation_eq
#print axioms Erdos936.ForcedExponentClosure.square_iff_wieferich_or_dvd
#print axioms Erdos936.ForcedExponentClosure.powerful_iff_nonWieferich_dvd
#print axioms Erdos936.ForcedExponentClosure.plus_powerful_iff_nonWieferich_dvd
#print axioms Erdos936.ForcedExponentClosure.step_dvd_iff
#print axioms Erdos936.ForcedExponentClosure.self_dvd_step
#print axioms Erdos936.ForcedExponentClosure.step_ne_zero
#print axioms Erdos936.ForcedExponentClosure.step_mono
#print axioms Erdos936.ForcedExponentClosure.powerful_iff_fixed
#print axioms Erdos936.ForcedExponentClosure.powerful_gcd
#print axioms Erdos936.ForcedExponentClosure.orbit_ne_zero
#print axioms Erdos936.ForcedExponentClosure.seed_dvd_orbit
#print axioms Erdos936.ForcedExponentClosure.orbit_dvd_powerful
#print axioms Erdos936.ForcedExponentClosure.step_double_of_ne
#print axioms Erdos936.ForcedExponentClosure.exponential_escape
#print axioms Erdos936.ForcedExponentClosure.exists_powerful_multiple_iff_stabilizes
#print axioms Erdos936.ForcedExponentClosure.stationary_is_least
#print axioms Erdos936.ForcedExponentClosure.eventual_iff_large_seeds_escape
#print axioms Erdos936.ForcedExponentClosure.simple_witness_forces
#print axioms Erdos936.ForcedExponentClosure.mersenne_prime_forces
#print axioms Erdos936.ForcedExponentClosure.prime_m127
#print axioms Erdos936.ForcedExponentClosure.three_chain
#print axioms Erdos936.ForcedExponentClosure.even_chain
#print axioms Erdos936.ForcedExponentClosure.plus_three_control
#print axioms Erdos936.ForcedExponentClosure.same_support_divisor
#print axioms Erdos936.ForcedExponentClosure.supportRad_pos
#print axioms Erdos936.ForcedExponentClosure.supportRad_dvd
#print axioms Erdos936.ForcedExponentClosure.prime_dvd_supportRad
#print axioms Erdos936.ForcedExponentClosure.radical_exponent_powerful
#print axioms Erdos936.ForcedExponentClosure.ray_descends
#print axioms Erdos936.ForcedExponentClosure.eventual_iff_prime_and_rays
