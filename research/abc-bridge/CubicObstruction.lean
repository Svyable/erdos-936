import LargestPrimeDescent
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# A cubic Wieferich obstruction for the Mersenne branch of Erdős #936

Largest-prime descent from PR #7 at dcefb903f314ccec755d4fa48289197e47dc90a2.
The cubic obstruction adds the residue of a nonsquare powerful number and
the supplementary law of quadratic reciprocity. No conjectural inputs.
-/

namespace Erdos936.CubicObstruction
open Erdos936.LargestPrimeDescent
open scoped BigOperators

/-- A powerful number congruent to 3 modulo 4 has a prime cube divisor
whose prime is itself 3 modulo 4. -/
theorem residue_cube {m : ℕ} (hm : m % 4 = 3) (h : m.Powerful) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q^3 ∣ m := by
  classical
  have hm0 : m ≠ 0 := by omega
  by_contra! hbad
  have hf (q : ℕ) (hq : q ∈ m.primeFactors) :
      q ^ m.factorization q % 4 = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hn2 : q ≠ 2 := by
      intro he
      subst q
      omega
    have ho := hp.mod_two_eq_one_iff_ne_two.mpr hn2
    have hc : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hc with h1 | h3
    · have hh : q ≡ 1 [MOD 4] := by exact h1
      simpa only [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 4)] using
        hh.pow (m.factorization q)
    · have hle : 2 ≤ m.factorization q :=
        (hp.pow_dvd_iff_le_factorization hm0).mp (h q hq)
      have hlt : ¬ 3 ≤ m.factorization q :=
        fun he => hbad q hp h3 ((hp.pow_dvd_iff_le_factorization hm0).mpr he)
      have he : m.factorization q = 2 := by omega
      rw [he, Nat.pow_mod, h3]
  have H (s : Finset ℕ) :
      (∀ q ∈ s, q ^ m.factorization q % 4 = 1) →
        (∏ q ∈ s, q ^ m.factorization q) % 4 = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self _ _),
        ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))]
  have hprod := H m.primeFactors hf
  rw [← Nat.prod_primeFactors_pow_factorization hm0] at hprod
  omega

private theorem mersenne_residue {p : ℕ} (hp : p.Prime) :
    (2^p-1 : ℕ) % 4 = 3 := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, p = j+2 := ⟨p-2,by have := hp.two_le; omega⟩
  rw [hj,pow_add]
  have hpos : 1 ≤ (2:ℕ)^j := Nat.one_le_two_pow
  show (2^j * 4 - 1) % 4 = 3
  omega

/-- A prime factor of a Mersenne value at prime exponent p has p | q-1.
The proof uses Fermat and the gcd identity, not a primitive-divisor premise. -/
theorem prime_exponent_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ 2^p-1) : p ∣ q-1 := by
  have hgt : p < q := prime_factor_gt_base (j := 1) hp hq (by simpa using hd)
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hc : (2:ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hf : q ∣ 2^(q-1)-1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hc).symm
  have hG := Nat.dvd_gcd hd hf
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hG
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (q-1)) with h1 | h2
  · rw [h1] at hG
    have hone : q ∣ 1 := by simpa using hG
    exact False.elim (hq.ne_one (Nat.dvd_one.mp hone))
  · simpa only [h2] using Nat.gcd_dvd_right p (q-1)

/-- For odd exponents all prime divisors have 2 as a quadratic residue.
In the residue class 3 modulo 4 this forces the class 7 modulo 8. -/
theorem odd_exponent_residue_seven {p q : ℕ} (hq : q.Prime)
    (hpodd : p % 2 = 1) (h3 : q % 4 = 3)
    (hd : q ∣ 2^p-1) : q % 8 = 7 := by
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hmod : 1 ≡ 2^p [MOD q] :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hd
  have hcast := (ZMod.natCast_eq_natCast_iff 1 (2^p) q).mpr hmod
  have hpow : (2 : ZMod q)^p = 1 := by simpa using hcast.symm
  have hsq : IsSquare (2 : ZMod q) := by
    rw [isSquare_iff_exists_sq]
    refine ⟨(2 : ZMod q)^((p+1)/2), ?_⟩
    have H : ((2 : ZMod q)^((p+1)/2))^2 = 2 := by
      rw [← pow_mul, show (p+1)/2*2 = p+1 by omega, pow_succ,hpow,one_mul]
    first | exact H | exact H.symm
  rcases (ZMod.exists_sq_eq_two_iff hq2).mp hsq with h1 | h7
  · omega
  · exact h7

/-- At a powerful prime exponent a cube-Wieferich prime in the class 7
modulo 8 is compulsory. Its cube already divides that Mersenne value. -/
theorem prime_powerful_cubic_witness {p : ℕ} (hp : p.Prime)
    (h : (2^p-1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ p ∣ q-1 ∧ q % 8 = 7 ∧
      q^3 ∣ 2^p-1 ∧ q^3 ∣ 2^(q-1)-1 := by
  obtain ⟨q,hq,h3,hcube⟩ := residue_cube (mersenne_residue hp) h
  have hd : q ∣ 2^p-1 := (dvd_pow_self q (by decide : 3 ≠ 0)).trans hcube
  have hgt := prime_factor_gt_base (j:=1) hp hq (by simpa using hd)
  have hpd := prime_exponent_dvd_pred hp hq hd
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact (by decide : ¬ (3:ℕ)^2 ∣ 3) (h 3 (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩))
  have h7 := odd_exponent_residue_seven hq (hp.mod_two_eq_one_iff_ne_two.mpr hp2) h3 hd
  exact ⟨q,hq,hgt,hpd,h7,hcube,
    hcube.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hpd)⟩

/-- Every nontrivial powerful Mersenne exponent forces a cubic Wieferich
prime at its largest prime-exponent divisor. -/
theorem powerful_forces_cubic_wieferich {n : ℕ} (hn : 1 < n)
    (h : (2^n-1).Powerful) :
    ∃ p q : ℕ, p.Prime ∧ p ∣ n ∧
      (∀ r : ℕ, r.Prime → r ∣ n → r ≤ p) ∧
      q.Prime ∧ p < q ∧ p ∣ q-1 ∧ q % 8 = 7 ∧
      q^3 ∣ 2^p-1 ∧ q^3 ∣ 2^(q-1)-1 := by
  obtain ⟨p,hp,hpd,hmax⟩ := exists_largest_prime hn
  have H : (2^p-1).Powerful := by
    simpa using powerful_at_largest_prime_power (j:=1) (by omega : n ≠ 0)
      hp (by simpa using hpd) hmax h
  obtain ⟨q,hq,hgt,hdiv,h7,hcube,hW⟩ := prime_powerful_cubic_witness hp H
  exact ⟨p,q,hp,hpd,hmax,hq,hgt,hdiv,h7,hcube,hW⟩

/-- Precise sufficient wall: no cubic Wieferich prime in class 7 mod 8
implies no nontrivial powerful Mersenne value. The hypothesis is open. -/
theorem no_exceptions_of_no_cubic_seven
    (h : ∀ q : ℕ, q.Prime → q % 8 = 7 → ¬ q^3 ∣ 2^(q-1)-1) :
    ∀ n : ℕ, 1 < n → ¬ (2^n-1).Powerful := by
  intro n hn hp
  obtain ⟨p,q,_,_,_,hq,_,_,h7,_,hW⟩ := powerful_forces_cubic_wieferich hn hp
  exact h q hq h7 hW

/-- The residue assumption matters: 9 is powerful but has no prime cube. -/
theorem square_boundary : (9:ℕ).Powerful ∧ ¬ (3:ℕ)^3 ∣ 9 := by
  constructor
  · intro p h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow (show p ∣ 3^2 from hd))
    subst p; decide
  · decide

#print axioms residue_cube
#print axioms prime_exponent_dvd_pred
#print axioms odd_exponent_residue_seven
#print axioms prime_powerful_cubic_witness
#print axioms powerful_forces_cubic_wieferich
#print axioms no_exceptions_of_no_cubic_seven
#print axioms square_boundary
end Erdos936.CubicObstruction


namespace Erdos936.OrderCompanion

theorem odd_split {q : ℕ} (hq : Odd q) (j : ℕ) :
    ∃ t : ℕ, q^(2*j+1)+1 = (q+1)*(2*t+1) := by
  obtain ⟨k,rfl⟩ := hq
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨(2*k+1)^2*t + (2*k+1)*k, ?_⟩
    rw [show 2*(j+1)+1=2*j+1+2 by omega, pow_add]
    calc
      _ = ((2*k+1)^(2*j+1)+1)*(2*k+1)^2+1-(2*k+1)^2 := by
        rw [add_mul, one_mul]; omega
      _ = _ := by
        rw [ht]
        apply Nat.sub_eq_of_eq_add
        ring

theorem no_perfect_power {q e n : ℕ} (hq : q.Prime) (he : 1 < e) (hn : 1 < n)
    (hqn : q ∣ 2^n-1) : 2^n-1 ≠ q^e := by
  have hm : 2^n % 4 = 0 := by
    obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
    rw [pow_add, show (2:ℕ)^2 = 4 by decide, Nat.mul_mod_left]
  have hh : 1 ≤ 2^n := Nat.one_le_two_pow
  have hodd := hq.odd_of_ne_two (by intro h; subst q; omega)
  intro h
  rcases Nat.even_or_odd e with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj, pow_add] at h
    have hc : q^j*q^j % 4 = 0 ∨ q^j*q^j % 4 = 1 := by
      rw [Nat.mul_mod]
      have : q^j%4 = 0 ∨ q^j%4 = 1 ∨ q^j%4 = 2 ∨ q^j%4 = 3 := by omega
      rcases this with H|H|H|H <;> rw [H] <;> decide
    omega
  · have hlt : q < q^e := by simpa using Nat.pow_lt_pow_right hq.one_lt he
    rw [hj] at h hlt
    obtain ⟨t,ht⟩ := odd_split hodd j
    have hd : 2*t+1 ∣ 2^n := ⟨q+1, by rw [mul_comm]; omega⟩
    have hc : Nat.Coprime (2*t+1) 2 := Nat.coprime_two_right.mpr ⟨t,rfl⟩
    have := (hc.pow_right n).eq_one_of_dvd hd
    have ht0 : t = 0 := by omega
    rw [ht0] at ht
    simp at ht
    omega

theorem companion {q n : ℕ} (hn : 1 < n) (hq : q.Prime) (hd : q^2 ∣ 2^n-1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ r ∣ 2^n-1 := by
  have hn0 : 2^n-1 ≠ 0 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hn
    omega
  have hq1 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hd
  by_contra hc
  have hs : (2^n-1).primeFactors = {q} := by
    ext r
    rw [Finset.mem_singleton, Nat.mem_primeFactors]
    exact ⟨fun h => Classical.byContradiction (fun hne => hc ⟨r,h.1,hne,h.2.1⟩),
      fun h => h.symm ▸ (show q.Prime ∧ q ∣ 2^n-1 ∧ 2^n-1 ≠ 0 from ⟨hq,hq1,hn0⟩)⟩
  have H := Nat.prod_primeFactors_pow_factorization hn0
  rw [hs,Finset.prod_singleton] at H
  exact no_perfect_power hq ((hq.pow_dvd_iff_le_factorization hn0).mp hd) hn hq1 H

#print axioms odd_split
#print axioms no_perfect_power
#print axioms companion

open Erdos936.LargestPrimeDescent Erdos936.CubicObstruction

/-- Two distinct witnesses at the *same* largest-prime layer. -/
theorem cubic_with_companion {n : ℕ} (hn : 1 < n) (h : (2^n-1).Powerful) :
    ∃ p q r : ℕ, p.Prime ∧ p ∣ n ∧ (∀ s : ℕ, s.Prime → s ∣ n → s ≤ p) ∧
    q.Prime ∧ r.Prime ∧ q ≠ r ∧ p < q ∧ p < r ∧ q % 8 = 7 ∧
    p ∣ q-1 ∧ p ∣ r-1 ∧ q^3 ∣ 2^p-1 ∧ r^2 ∣ 2^p-1 ∧
    q^3 ∣ 2^(q-1)-1 ∧ r^2 ∣ 2^(r-1)-1 := by
  obtain ⟨p,q,hp,hpd,hmax,hq,hg,hdiv,h7,hcube,hW⟩ :=
    powerful_forces_cubic_wieferich hn h
  have H : (2^p-1).Powerful := by
    simpa using powerful_at_largest_prime_power (j:=1) (by omega : n ≠ 0)
      hp (by simpa using hpd) hmax h
  obtain ⟨r,hr,hrq,hrd⟩ :=
    companion hp.one_lt hq ((pow_dvd_pow q (by decide : 2 ≤ 3)).trans hcube)
  have hgt := prime_factor_gt_base (j:=1) hp hr (by simpa using hrd)
  have hd := prime_exponent_dvd_pred hp hr hrd
  have hne : 2^p-1 ≠ 0 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hp.one_lt
    omega
  have hs := H r (Nat.mem_primeFactors.mpr ⟨hr,hrd,hne⟩)
  exact ⟨p,q,r,hp,hpd,hmax,hq,hr,hrq.symm,hg,hgt,h7,hdiv,hd,hcube,hs,hW,
    hs.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)⟩

#print axioms cubic_with_companion
end Erdos936.OrderCompanion
