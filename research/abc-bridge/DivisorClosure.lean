import LargestPrimeDescent
import UEquivalence
import Mathlib.Tactic

/-!
# Exact divisor closure for powerful Mersenne exponents

Bridge UEquivalence (#2) and square_transport (#7, dcefb903f314ccec755d4fa48289197e47dc90a2).
Every simple prime of an earlier divisor-exponent is forced into the
multiplier. No assumption about the distribution of non-Wieferich primes.
-/
namespace Erdos936.DivisorClosure
open Erdos936.LargestPrimeDescent

private theorem mersenne_ne_zero' {n : ℕ} (hn : n ≠ 0) :
    2^n - 1 ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j+1 := ⟨n-1, by omega⟩
  rw [pow_succ]
  have h : 1 ≤ (2 : ℕ)^j := Nat.one_le_two_pow
  omega

/-- A simple prime at a divisor exponent must divide the multiplier. -/
theorem simple_prime_forced {d k p : ℕ}
    (hd : d ≠ 0) (hk : k ≠ 0) (hp : p.Prime)
    (hpd : p ∣ 2^d-1) (hnsq : ¬ p^2 ∣ 2^d-1)
    (h : (2^(d*k)-1).Powerful) : p ∣ k := by
  by_contra hpk
  have hpm : p ∣ 2^(d*k)-1 :=
    hpd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (show d ∣ d*k from ⟨k,rfl⟩))
  have hsq := h p (Nat.mem_primeFactors.mpr
    ⟨hp,hpm,mersenne_ne_zero' (Nat.mul_ne_zero hd hk)⟩)
  exact hnsq (square_transport hp hd hpd hpk hsq)

private theorem radical_dvd' {k : ℕ} (hk : k ≠ 0) :
    (∏ p ∈ k.primeFactors,p) ∣ k := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hk]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact dvd_pow_self p ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    hk (Nat.dvd_of_mem_primeFactors hp)).ne'

/-- The entire simple-prime kernel, not just one chosen prime, divides
the multiplier of every divisor-exponent of a powerful Mersenne value. -/
theorem kernel_forced {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0)
    (h : (2^(d*k)-1).Powerful) : UEquivalence.U d ∣ k := by
  have hsub : (UEquivalence.U d).primeFactors ⊆ k.primeFactors := by
    intro p hp
    obtain ⟨hpp,hpd,hnsq⟩ := UEquivalence.mem_primeFactors_U.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp,simple_prime_forced hd hk hpp hpd hnsq h,hk⟩
  rw [UEquivalence.U, ← UEquivalence.primeFactors_U]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (radical_dvd' hk)

/-- Every divisor d of an exceptional positive exponent forces d*U(d)
to divide that same exponent. -/
theorem forced_divisor {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0)
    (hdn : d ∣ n) (h : (2^n-1).Powerful) :
    d * UEquivalence.U d ∣ n := by
  obtain ⟨k,hk⟩ := hdn
  have hk0 : k ≠ 0 := by intro hz; exact hn (by simp [hk,hz])
  have hU := kernel_forced hd hk0 (hk ▸ h)
  rw [hk]
  exact Nat.mul_dvd_mul_left d hU

/-- Exact divisor-closure characterization, with all d at the same n. -/
theorem powerful_iff_divisor_closed {n : ℕ} (hn : n ≠ 0) :
    (2^n-1).Powerful ↔
    ∀ d : ℕ, d ≠ 0 → d ∣ n → d * UEquivalence.U d ∣ n := by
  constructor
  · intro h d hd hdn
    exact forced_divisor hd hn hdn h
  · intro h
    have hU : UEquivalence.U n ∣ 1 :=
      (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hn)).mp
        (by simpa only [Nat.mul_one] using h n hn (dvd_refl n))
    have h1 : UEquivalence.U n = 1 := Nat.dvd_one.mp hU
    intro p hp
    by_contra hs
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hd := UEquivalence.dvd_U_of_prime_dvd_not_sq_dvd hpp hpd hs
    rw [h1] at hd
    exact hpp.ne_one (Nat.dvd_one.mp hd)

/-- Convenience for explicit prime forcing along a divisor edge. -/
theorem force_prime_of_divisor {n d p : ℕ} (hn : n ≠ 0) (hd : d ≠ 0)
    (h : (2^n-1).Powerful) (hdn : d ∣ n)
    (hp : p.Prime) (hpd : p ∣ 2^d-1) (hnsq : ¬ p^2 ∣ 2^d-1) :
    p ∣ n := by
  obtain ⟨k,hk⟩ := hdn
  have hk0 : k ≠ 0 := by intro hz; exact hn (by simp [hk,hz])
  rw [hk]
  exact dvd_mul_of_dvd_right (simple_prime_forced hd hk0 hp hpd hnsq (hk ▸ h)) d

/-- A finite forcing chain, not an exhaustive search: every positive even
exception must be divisible by 2*3*7*43*127*337 = 77294994. -/
theorem even_exception_forced {n : ℕ} (hn : n ≠ 0) (he : 2 ∣ n)
    (h : (2^n-1).Powerful) :
    2*3*7*43*127*337 ∣ n := by
  have h3 : 3 ∣ n := force_prime_of_divisor hn (by decide) h he
    (by decide) (by decide) (by decide)
  have h7 : 7 ∣ n := force_prime_of_divisor hn (by decide) h h3
    (by decide) (by decide) (by decide)
  have h127 : 127 ∣ n := force_prime_of_divisor hn (by decide) h h7
    (by decide) (by decide) (by decide)
  have h14 : 14 ∣ n := (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd he h7
  have h43 : 43 ∣ n := force_prime_of_divisor hn (by decide) h h14
    (by decide) (by decide) (by decide)
  have h21 : 21 ∣ n := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7
  have h337 : 337 ∣ n := force_prime_of_divisor hn (by decide) h h21
    (by decide) (by decide) (by decide)
  have h6 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd he h3
  have h42 := (by decide : Nat.Coprime (2*3) 7).mul_dvd_of_dvd_of_dvd h6 h7
  have h1806 := (by decide : Nat.Coprime (2*3*7) 43).mul_dvd_of_dvd_of_dvd h42 h43
  have hnext := (by decide : Nat.Coprime (2*3*7*43) 127).mul_dvd_of_dvd_of_dvd h1806 h127
  exact (by decide : Nat.Coprime (2*3*7*43*127) 337).mul_dvd_of_dvd_of_dvd hnext h337

/-- A concrete non-powerful control at the first even exponent. -/
theorem first_forcing_control :
    3 ∣ 2^(2 : ℕ)-1 ∧ ¬ 3^2 ∣ 2^(2 : ℕ)-1 ∧
    7 ∣ 2^(3 : ℕ)-1 ∧ ¬ 7^2 ∣ 2^(3 : ℕ)-1 := by decide

#print axioms simple_prime_forced
#print axioms kernel_forced
#print axioms forced_divisor
#print axioms powerful_iff_divisor_closed
#print axioms force_prime_of_divisor
#print axioms even_exception_forced
#print axioms first_forcing_control
end Erdos936.DivisorClosure
