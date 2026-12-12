import AbcBridge
import Mathlib.GroupTheory.OrderOfElement

/-! Unconditional largest-prime descent for powerful Mersenne terms.
Classical order and LTE ingredients. Not a resolution of eventual finiteness. -/

namespace Erdos936.LargestPrimeDescent

/-- A prime dividing a Mersenne term at a prime-power exponent q^k exceeds q. -/
theorem prime_lt_mersenne_prime_divisor {p q k : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hd : p ∣ 2 ^ (q ^ k) - 1) : q < p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ (q ^ k) - 1) p).mpr hd
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one] at hz
  have hpow : (2 : ZMod p) ^ (q ^ k) = 1 := sub_eq_zero.mp hz
  have hne : (2 : ZMod p) ≠ 1 := by
    intro he
    have hz' : (1 : ZMod p) = 0 := by
      calc
        1 = 2 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact one_ne_zero hz'
  have hne0 : (2 : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow (pow_ne_zero k hq.ne_zero)] at hpow
    exact zero_ne_one hpow
  have ho : orderOf (2 : ZMod p) ∣ q ^ k := orderOf_dvd_of_pow_eq_one hpow
  have ho1 : orderOf (2 : ZMod p) ≠ 1 :=
    fun he => hne (orderOf_eq_one_iff.mp he)
  obtain ⟨d, hdp, hdo⟩ := Nat.exists_prime_and_dvd ho1
  have hdq : d ∣ q := hdp.dvd_of_dvd_pow (hdo.trans ho)
  have he : d = q := (Nat.prime_dvd_prime_iff_eq hdp hq).mp hdq
  have hqp : q ∣ p - 1 := by
    rw [← he]
    exact hdo.trans (ZMod.orderOf_dvd_card_sub_one hne0)
  have hle := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) hqp
  omega

/-- A multiplier coprime to p preserves the complete extended multiplicity. -/
theorem emultiplicity_mersenne_mul_of_not_dvd {p m l : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ m - 1) (hl : ¬ p ∣ l) :
    emultiplicity p (2 ^ (m * l) - 1) = emultiplicity p (2 ^ m - 1) := by
  have hn2 : ¬ p ∣ 2 ^ m := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have e := Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hp2)
    (x := 2 ^ m) (y := 1) hd hn2 l
  rw [one_pow, ← pow_mul, emultiplicity_eq_zero.mpr hl, add_zero] at e
  exact e

/-- Powerful Mersenne terms descend to a prime-power divisor whose base is
at least every prime dividing the exponent. -/
theorem powerful_mersenne_prime_power_descent {n q k : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hd : q ^ k ∣ n)
    (hmax : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q)
    (h : (2 ^ n - 1).Powerful) : (2 ^ (q ^ k) - 1).Powerful := by
  intro p hpm
  obtain ⟨hp, hpdiv, _⟩ := Nat.mem_primeFactors.mp hpm
  have hlt := prime_lt_mersenne_prime_divisor hp hq hpdiv
  have hp2 : p ≠ 2 := by have := hq.two_le; omega
  have hpn : ¬ p ∣ n := fun hd' => (not_le_of_gt hlt) (hmax p hp hd')
  obtain ⟨l, hl⟩ := hd
  have hpl : ¬ p ∣ l := fun h' => hpn (by rw [hl]; exact dvd_mul_of_dvd_right h' (q ^ k))
  have e := emultiplicity_mersenne_mul_of_not_dvd hp hp2 hpdiv hpl
  rw [← hl] at e
  have hpdivn : p ∣ 2 ^ n - 1 := by
    have h1 : ((1 : ℕ) : ℕ∞) ≤ emultiplicity p (2 ^ (q ^ k) - 1) :=
      pow_dvd_iff_le_emultiplicity.mp (by simpa using hpdiv)
    rw [← e] at h1
    simpa using (pow_dvd_iff_le_emultiplicity.mpr h1 : p ^ 1 ∣ 2 ^ n - 1)
  have hne : 2 ^ n - 1 ≠ 0 := by
    have hh : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hs := h p (Nat.mem_primeFactors.mpr ⟨hp, hpdivn, hne⟩)
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [← e]
  exact pow_dvd_iff_le_emultiplicity.mp hs

/-- Every nontrivial powerful Mersenne number forces one at a prime exponent. -/
theorem exists_powerful_prime_exponent_of_powerful {n : ℕ} (hn : 2 ≤ n)
    (h : (2 ^ n - 1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (2 ^ q - 1).Powerful := by
  classical
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hnonempty : n.primeFactors.Nonempty :=
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  let q := n.primeFactors.max' hnonempty
  have hqm : q ∈ n.primeFactors := Finset.max'_mem n.primeFactors hnonempty
  obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
  have hmax (a : ℕ) (ha : a.Prime) (had : a ∣ n) : a ≤ q :=
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨ha, had, by omega⟩)
  refine ⟨q, hq, hqd, ?_⟩
  simpa only [pow_one] using powerful_mersenne_prime_power_descent
    (show 0 < n by omega) hq (k := 1) (by simpa using hqd) hmax h

/-- The stronger all-exponents assertion is equivalent to its prime restriction.
This is not the eventual-finiteness statement. -/
theorem all_mersenne_not_powerful_iff_prime :
    (∀ n : ℕ, 2 ≤ n → ¬ (2 ^ n - 1).Powerful) ↔
      (∀ q : ℕ, q.Prime → ¬ (2 ^ q - 1).Powerful) := by
  constructor
  · intro h q hq
    exact h q hq.two_le
  · intro h n hn hnP
    obtain ⟨q, hq, _, hqP⟩ := exists_powerful_prime_exponent_of_powerful hn hnP
    exact h q hq hqP

/-- An arbitrary multiplier can erase an exponent-one witness. -/
example : 3 ∣ (2 : ℕ)^2 - 1 ∧ ¬ 3^2 ∣ (2 : ℕ)^2 - 1 ∧
    3^2 ∣ (2 : ℕ)^6 - 1 := by norm_num

end Erdos936.LargestPrimeDescent

#print axioms Erdos936.LargestPrimeDescent.prime_lt_mersenne_prime_divisor
#print axioms Erdos936.LargestPrimeDescent.emultiplicity_mersenne_mul_of_not_dvd
#print axioms Erdos936.LargestPrimeDescent.powerful_mersenne_prime_power_descent
#print axioms Erdos936.LargestPrimeDescent.exists_powerful_prime_exponent_of_powerful
#print axioms Erdos936.LargestPrimeDescent.all_mersenne_not_powerful_iff_prime
