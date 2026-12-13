import AbcBridge
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Largest-prime descent for powerful Mersenne values

Unconditional descent using the exact exponent contribution in LTE.
The definition of Powerful is the one in the repository's AbcBridge.
No abc hypothesis, no assumption about the distribution of Wieferich primes.
-/

namespace Erdos936.LargestPrimeDescent

private lemma mersenne_ne_zero {n : ℕ} (hn : n ≠ 0) :
    2 ^ n - 1 ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  have h : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  omega

private lemma prime_ne_two_of_dvd {q n : ℕ} (hn : n ≠ 0)
    (hd : q ∣ 2 ^ n - 1) : q ≠ 2 := by
  rintro rfl
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at hd
  have h : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  omega

/-- Multiplication of an exponent by k cannot lift a prime to a square
unless it already divides the exponent multiplier k or the old value twice. -/
theorem square_transport {q d k : ℕ} (hq : q.Prime) (hd : d ≠ 0)
    (hqd : q ∣ 2 ^ d - 1) (hqk : ¬ q ∣ k)
    (hsq : q ^ 2 ∣ 2 ^ (d * k) - 1) :
    q ^ 2 ∣ 2 ^ d - 1 := by
  have hq2 := prime_ne_two_of_dvd hd hqd
  have hnot : ¬ q ∣ 2 ^ d := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have H := Nat.emultiplicity_pow_sub_pow hq (hq.odd_of_ne_two hq2)
    (x := 2 ^ d) (y := 1) hqd hnot k
  rw [one_pow, ← pow_mul, emultiplicity_eq_zero.mpr hqk, add_zero] at H
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [← H]
  exact pow_dvd_iff_le_emultiplicity.mp hsq

/-- Exact descent whenever no prime of the old value divides the multiplier. -/
theorem powerful_descends {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0)
    (hcop : (2 ^ d - 1).Coprime k)
    (h : (2 ^ (d * k) - 1).Powerful) : (2 ^ d - 1).Powerful := by
  intro q hq
  obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqk : ¬ q ∣ k := by
    intro hdiv
    have H := Nat.dvd_gcd hqd hdiv
    rw [show Nat.gcd (2 ^ d - 1) k = 1 from hcop] at H
    have := Nat.le_of_dvd (by decide : 0 < 1) H
    have := hp.two_le
    omega
  apply square_transport hp hd hqd hqk
  apply h q
  exact Nat.mem_primeFactors.mpr ⟨hp,
    hqd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (show d ∣ d * k from ⟨k, rfl⟩)),
    mersenne_ne_zero (Nat.mul_ne_zero hd hk)⟩

/-- Every prime factor at a prime-power exponent P^j exceeds P.
Uses FLT and the gcd identity, not a primitive-divisor theorem. -/
theorem prime_factor_gt_base {P j q : ℕ} (hP : P.Prime) (hq : q.Prime)
    (hqd : q ∣ 2 ^ (P ^ j) - 1) : P < q := by
  by_contra! hle
  have hq2 := prime_ne_two_of_dvd (pow_ne_zero _ hP.ne_zero) hqd
  have hcop : (2 : ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hfer : q ∣ 2 ^ (q - 1) - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hcop).symm
  have hpos : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hlt : q - 1 < P := by have := hq.two_le; omega
  have hpc : P.Coprime (q - 1) := Nat.coprime_of_lt_prime hpos hlt hP
  have hgcd : Nat.gcd (P ^ j) (q - 1) = 1 := hpc.pow_left j
  have H := Nat.dvd_gcd hqd hfer
  rw [Nat.pow_sub_one_gcd_pow_sub_one, hgcd] at H
  have h1 : q ∣ 1 := by simpa using H
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  have := hq.two_le
  omega

/-- Main descent: if P is the largest prime divisor of n, every P-power
divisor of n has a powerful Mersenne value when n does. -/
theorem powerful_at_largest_prime_power {n P j : ℕ} (hn : n ≠ 0)
    (hP : P.Prime) (hdiv : P ^ j ∣ n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ P)
    (h : (2 ^ n - 1).Powerful) :
    (2 ^ (P ^ j) - 1).Powerful := by
  obtain ⟨k, hk⟩ := hdiv
  have hkn : k ≠ 0 := by
    intro hz
    apply hn
    simp [hk, hz]
  have hcop : (2 ^ (P ^ j) - 1).Coprime k := by
    apply Nat.coprime_of_dvd'
    intro q hq hqd hqk
    have hqn : q ∣ n := by
      rw [hk]
      exact dvd_mul_of_dvd_right hqk _
    exact False.elim ((not_lt_of_ge (hmax q hq hqn))
      (prime_factor_gt_base hP hq hqd))
  exact powerful_descends (pow_ne_zero _ hP.ne_zero) hkn hcop (hk ▸ h)

/-- There is a largest prime divisor of every integer > 1. -/
theorem exists_largest_prime {n : ℕ} (hn : 1 < n) :
    ∃ P : ℕ, P.Prime ∧ P ∣ n ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≤ P := by
  classical
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hne : n.primeFactors.Nonempty :=
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  let P := n.primeFactors.max' hne
  have hmem : P ∈ n.primeFactors := Finset.max'_mem _ hne
  obtain ⟨hP, hPd, _⟩ := Nat.mem_primeFactors.mp hmem
  refine ⟨P, hP, hPd, ?_⟩
  intro q hq hqd
  exact Finset.le_max' _ q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)

/-- Any nontrivial powerful Mersenne value gives a prime-exponent one.
The converse is immediate. This is an exact reduction of the stronger
no-exceptions question, not an equivalence for eventual non-powerfulness. -/
theorem no_exceptions_iff_prime_exponents :
    (∀ n : ℕ, 1 < n → ¬ (2 ^ n - 1).Powerful) ↔
    (∀ p : ℕ, p.Prime → ¬ (2 ^ p - 1).Powerful) := by
  constructor
  · intro h p hp
    exact h p hp.one_lt
  · intro h n hn hnP
    obtain ⟨P, hP, hPd, hmax⟩ := exists_largest_prime hn
    have H := powerful_at_largest_prime_power (j := 1) (by omega : n ≠ 0)
      hP (by simpa using hPd) hmax hnP
    exact h P hP (by simpa using H)

/-- A single exact prime witness rules out an entire maximal-prime class. -/
theorem exclude_largest_prime_power {n P j q : ℕ} (hn : n ≠ 0)
    (hP : P.Prime) (hdiv : P ^ j ∣ n)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ P)
    (hq : q.Prime) (hqd : q ∣ 2 ^ (P ^ j) - 1)
    (hq2 : ¬ q ^ 2 ∣ 2 ^ (P ^ j) - 1) :
    ¬ (2 ^ n - 1).Powerful := by
  intro h
  exact hq2 (powerful_at_largest_prime_power hn hP hdiv hmax h q
    (Nat.mem_primeFactors.mpr ⟨hq, hqd, mersenne_ne_zero (pow_ne_zero _ hP.ne_zero)⟩))

/-- Explicit infinite class: the largest prime divisor is 11, even though
the Mersenne value at prime exponent 11 is composite. -/
theorem exclude_largest_eleven {n : ℕ} (hn : n ≠ 0) (hdiv : 11 ∣ n)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 11) :
    ¬ (2 ^ n - 1).Powerful := by
  exact exclude_largest_prime_power (P := 11) (j := 1) (q := 23) hn
    (by decide) (by simpa using hdiv) hmax (by decide) (by decide) (by decide)

-- Boundary: a nonmaximal prime divisor of the exponent need not preserve a
-- simple valuation: 3 occurs once at exponent 2, twice at exponent 6.
theorem nonmaximal_lift_control :
    3 ∣ 2 ^ (2 : ℕ) - 1 ∧ ¬ 3 ^ 2 ∣ 2 ^ (2 : ℕ) - 1 ∧
    3 ^ 2 ∣ 2 ^ (6 : ℕ) - 1 := by decide

end Erdos936.LargestPrimeDescent

#print axioms Erdos936.LargestPrimeDescent.square_transport
#print axioms Erdos936.LargestPrimeDescent.powerful_descends
#print axioms Erdos936.LargestPrimeDescent.prime_factor_gt_base
#print axioms Erdos936.LargestPrimeDescent.powerful_at_largest_prime_power
#print axioms Erdos936.LargestPrimeDescent.exists_largest_prime
#print axioms Erdos936.LargestPrimeDescent.no_exceptions_iff_prime_exponents
#print axioms Erdos936.LargestPrimeDescent.exclude_largest_prime_power
#print axioms Erdos936.LargestPrimeDescent.exclude_largest_eleven
#print axioms Erdos936.LargestPrimeDescent.nonmaximal_lift_control
