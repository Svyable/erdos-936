import AbcBridge

/-!
# Fixed exponent strata for the plus variant of Erdős 936

The implication uses the plus variant as a premise. It does not prove the variant.
The exponent stratum is given by odd multiples of a fixed power of two.
-/

open Filter Nat Finset

namespace Erdos936.OrderStrata

/-- Prime divisors of any plus value in the dyadic exponent stratum indexed by j,
restricted to non-Wieferich primes. -/
def InStratum (j p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬ IsWieferichPrime p ∧
    ∃ m : ℕ, Odd m ∧ p ∣ 2 ^ (2 ^ j * m) + 1

private lemma two_not_dvd_plus {n : ℕ} (hn : 0 < n) : ¬ 2 ∣ 2 ^ n + 1 := by
  intro hd
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk, pow_succ] at hd
  omega

/-- A Wieferich prime dividing a plus value divides it to order at least two. -/
lemma sq_dvd_plus_of_wieferich {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hw : IsWieferichPrime p) (hd : p ∣ 2 ^ n + 1) :
    p ^ 2 ∣ 2 ^ n + 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact two_not_dvd_plus hn hd
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hnot : ¬ p ∣ 2 ^ n - 1 := by
    intro h'
    have h2 := Nat.dvd_sub hd h'
    rw [show 2 ^ n + 1 - (2 ^ n - 1) = 2 by omega] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hfac : 2 ^ (2 * n) - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
    rw [mul_comm 2, pow_mul, sq, show (1 : ℕ) = 1 * 1 from rfl,
      Nat.mul_self_sub_mul_self_eq, mul_comm]
  have hd2 : p ∣ 2 ^ (2 * n) - 1 := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hd _
  have hsq := AbcBridge.sq_dvd_of_wieferich hp hp2 (by omega) hw hd2
  rw [hfac] at hsq
  exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnot)).dvd_of_dvd_mul_left hsq

/-- When p also divides the exponent, divisibility of the plus value lifts automatically. -/
lemma sq_dvd_plus_of_dvd_exponent {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hpn : p ∣ n) (hd : p ∣ 2 ^ n + 1) :
    p ^ 2 ∣ 2 ^ n + 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact two_not_dvd_plus hn hd
  obtain ⟨k, rfl⟩ := hpn
  have : Fact p.Prime := ⟨hp⟩
  rw [mul_comm p k, pow_mul] at hd ⊢
  have hz := (ZMod.natCast_eq_zero_iff ((2 ^ k) ^ p + 1) p).mpr hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.pow_card] at hz
  have hkd : p ∣ 2 ^ k + 1 := (ZMod.natCast_eq_zero_iff (2 ^ k + 1) p).mp (by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hz)
  have hn2 : ¬ p ∣ 2 ^ k := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have H := Nat.emultiplicity_pow_add_pow hp (hp.odd_of_ne_two hp2)
    (x := 2 ^ k) (y := 1) hkd hn2 (hp.odd_of_ne_two hp2)
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [one_pow] at H
  rw [H]
  have h₁ := pow_dvd_iff_le_emultiplicity.mp (show p ^ 1 ∣ 2 ^ k + 1 by simpa using hkd)
  have h₂ := pow_dvd_iff_le_emultiplicity.mp (show p ^ 1 ∣ p by simp)
  calc
    ((2 : ℕ) : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ _ := add_le_add h₁ h₂

private lemma odd_prod (S : Finset ℕ) (hh : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
      rw [Finset.prod_insert h]
      exact (hh p (Finset.mem_insert_self p S)).mul
        (ih fun q hq => hh q (Finset.mem_insert_of_mem hq))

/-- Eventual non-powerfulness of the plus sequence forces infinitely many
non-Wieferich primes in each fixed dyadic exponent stratum. -/
theorem infinite_nonWieferich_each_stratum
    (h : Erdos936.EventuallyNotPowerful (2 ^ · + 1)) (j : ℕ) :
    {p : ℕ | InStratum j p}.Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  set S := hf.toFinset
  set P := ∏ p ∈ S, p
  have hoddP : Odd P := odd_prod S fun q hq => by
    have hs := (hf.mem_toFinset.mp hq : InStratum j q)
    exact hs.1.odd_of_ne_two hs.2.1
  have hP : 0 < P := Finset.prod_pos fun q hq =>
    (hf.mem_toFinset.mp hq : InStratum j q).1.pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let k := 2 * N + 1
  let m := k * P
  let n := 2 ^ j * m
  have hk : Odd k := ⟨N, rfl⟩
  have hm : Odd m := hk.mul hoddP
  have hn : 0 < n := Nat.mul_pos (by positivity) (Nat.mul_pos (by dsimp [k]; omega) hP)
  have hnN : N ≤ n := by
    have h₁ : k ≤ m := by
      dsimp [m]
      simpa using Nat.mul_le_mul_left k (show 1 ≤ P by omega)
    have h₂ : m ≤ n := by
      dsimp [n]
      have hpow : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
      simpa using Nat.mul_le_mul_right m hpow
    have hNk : N ≤ k := by dsimp [k]; omega
    exact hNk.trans (h₁.trans h₂)
  apply hN n hnN
  intro p hp
  obtain ⟨hpp, hd, -⟩ := Nat.mem_primeFactors.mp hp
  by_contra hh
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact two_not_dvd_plus hn hd
  have hw : ¬ IsWieferichPrime p := fun hw =>
    hh (sq_dvd_plus_of_wieferich hpp hn hw hd)
  have hs : p ∈ S := hf.mem_toFinset.mpr ⟨hpp, hp2, hw, m, hm, hd⟩
  have hpP : p ∣ P := Finset.dvd_prod_of_mem (fun q : ℕ => q) hs
  have hpm : p ∣ m := dvd_mul_of_dvd_right hpP k
  have hpn : p ∣ n := dvd_mul_of_dvd_right hpm (2 ^ j)
  exact hh (sq_dvd_plus_of_dvd_exponent hpp hn hpn hd)

end Erdos936.OrderStrata

#print axioms Erdos936.OrderStrata.sq_dvd_plus_of_wieferich
#print axioms Erdos936.OrderStrata.sq_dvd_plus_of_dvd_exponent
#print axioms Erdos936.OrderStrata.infinite_nonWieferich_each_stratum
