import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Primorial

/-!
# Sparse arithmetic-derivative obstructions for Erdős #936

The arithmetic derivative is Pasten's, restricted to the prime factors of
the argument: https://arxiv.org/abs/2106.16165. This file gives necessary
conditions on integer prime weights. It does not assert existence of small
derivatives, abc, or any eventual non-powerfulness statement.
-/

open scoped BigOperators

namespace Erdos936.SparseDerivative

/-- Integer derivation determined by its weights on primes. -/
def deriv (w : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ p ∈ m.primeFactors, ((m / p * m.factorization p : ℕ) : ℤ) * w p

/-- Product of the distinct active primes among the prime divisors of m. -/
def activeProduct (w : ℕ → ℤ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => w p ≠ 0), p

/-- Removing all but one copy of each prime gives a divisor. -/
lemma prod_primeFactors_dvd {m : ℕ} (hm : m ≠ 0) :
    (∏ p ∈ m.primeFactors, p) ∣ m := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact dvd_pow_self p ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)).ne'

lemma activeProduct_dvd {w : ℕ → ℤ} {m : ℕ} (hm : m ≠ 0) :
    activeProduct w m ∣ m := by
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (prod_primeFactors_dvd hm)

/-- If every active prime divides r and m=d*r, every term is divisible by d. -/
theorem cofactor_dvd_deriv (w : ℕ → ℤ) (m d r : ℕ) (hm : m = d * r)
    (hw : ∀ p ∈ m.primeFactors, w p ≠ 0 → p ∣ r) : (d : ℤ) ∣ deriv w m := by
  unfold deriv
  apply Finset.dvd_sum
  intro p hp
  by_cases hz : w p = 0
  · simp [hz]
  have he : m / p = d * (r / p) := by rw [hm, Nat.mul_div_assoc _ (hw p hp hz)]
  rw [he, Nat.mul_assoc, Nat.cast_mul, mul_assoc]
  exact dvd_mul_right _ _

/-- The cofactor left by dividing out the active primes divides the derivation. -/
theorem activeCofactor_dvd_deriv (w : ℕ → ℤ) {m : ℕ} (hm : m ≠ 0) :
    ((m / activeProduct w m : ℕ) : ℤ) ∣ deriv w m := by
  apply cofactor_dvd_deriv w m _ (activeProduct w m)
  · exact (Nat.div_mul_cancel (activeProduct_dvd hm)).symm
  · intro p hp hwp
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hwp⟩)

/-- The squareful cofactor divides the derivation even with unrestricted weights. -/
theorem radicalCofactor_dvd_deriv (w : ℕ → ℤ) {m : ℕ} (hm : m ≠ 0) :
    ((m / (∏ p ∈ m.primeFactors, p) : ℕ) : ℤ) ∣ deriv w m := by
  apply cofactor_dvd_deriv w m _ (∏ p ∈ m.primeFactors, p)
  · exact (Nat.div_mul_cancel (prod_primeFactors_dvd hm)).symm
  · exact fun p hp _ => Finset.dvd_prod_of_mem _ hp

/-- With only one active coordinate, the derivation is that coordinate's term. -/
lemma deriv_of_single (w : ℕ → ℤ) {m q : ℕ} (hq : q ∈ m.primeFactors)
    (hw : ∀ p ∈ m.primeFactors, p ≠ q → w p = 0) :
    deriv w m = ((m / q * m.factorization q : ℕ) : ℤ) * w q := by
  unfold deriv
  apply Finset.sum_eq_single_of_mem q hq
  intro p hp hne
  simp [hw p hp hne]

/-- On a coprime pair with equal nonzero derivatives, a single active prime
on the second side must carry at least the radical cofactor of the first
side, divided by its exponent. -/
theorem single_active_weight_floor (w : ℕ → ℤ) {N M q : ℕ} (hN : N ≠ 0)
    (hcop : N.Coprime M) (hq : q ∈ M.primeFactors)
    (hw : ∀ p ∈ M.primeFactors, p ≠ q → w p = 0)
    (he : deriv w N = deriv w M) (hnz : deriv w M ≠ 0) :
    N / (∏ p ∈ N.primeFactors, p) ≤ M.factorization q * (w q).natAbs := by
  let D := N / (∏ p ∈ N.primeFactors, p)
  have hd : D ∣ N := ⟨_, (Nat.div_mul_cancel (prod_primeFactors_dvd hN)).symm⟩
  have hx : (D : ℤ) ∣ deriv w M := he ▸ radicalCofactor_dvd_deriv w hN
  rw [deriv_of_single w hq hw, Nat.cast_mul, mul_assoc] at hx hnz
  have hab := Int.natAbs_dvd_natAbs.mpr hx
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at hab
  have hm : M / q ∣ M := ⟨_, (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq)).symm⟩
  have hc : D.Coprime (M / q) := (hcop.coprime_dvd_left hd).coprime_dvd_right hm
  apply Nat.le_of_dvd _ (hc.dvd_of_dvd_mul_left hab)
  have hv : M.factorization q ≠ 0 := ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)).ne'
  have hq0 : w q ≠ 0 := by
    intro hz
    simp [hz] at hnz
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv) (Int.natAbs_pos.mpr hq0)

#print axioms Erdos936.SparseDerivative.activeCofactor_dvd_deriv
#print axioms Erdos936.SparseDerivative.radicalCofactor_dvd_deriv
#print axioms Erdos936.SparseDerivative.single_active_weight_floor

/-- The exact arithmetic derivative of a positive power of two. -/
lemma deriv_two_pow (w : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    deriv w (2 ^ n) = ((2 ^ n / 2 : ℕ) : ℤ) * (n * w 2) := by
  rw [deriv, Nat.primeFactors_prime_pow hn Nat.prime_two, Finset.sum_singleton,
    Nat.factorization_pow_self Nat.prime_two, Nat.cast_mul, mul_assoc]

/-- With arbitrary support on M, its active cofactor must divide the
exponent times the active weight at 2. -/
theorem activeCofactor_dvd_power_weight (w : ℕ → ℤ) {n M : ℕ}
    (hn : n ≠ 0) (hM : M ≠ 0) (hc : (2 ^ n).Coprime M)
    (he : deriv w (2 ^ n) = deriv w M) :
    M / activeProduct w M ∣ n * (w 2).natAbs := by
  have hd : M / activeProduct w M ∣ M :=
    ⟨_, (Nat.div_mul_cancel (activeProduct_dvd hM)).symm⟩
  have ha : ((M / activeProduct w M : ℕ) : ℤ) ∣ deriv w (2 ^ n) :=
    he.symm ▸ activeCofactor_dvd_deriv w hM
  rw [deriv_two_pow w hn] at ha
  have hv := Int.natAbs_dvd_natAbs.mpr ha
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at hv
  have hn2 : 2 ^ n / 2 ∣ 2 ^ n :=
    ⟨2, (Nat.div_mul_cancel (dvd_pow_self 2 hn)).symm⟩
  exact ((hc.symm.coprime_dvd_left hd).coprime_dvd_right hn2).dvd_of_dvd_mul_left hv

/-- Product filter for the unrestricted-support search on a power-of-two
triple. The same bound covers either sign when M is the adjacent value. -/
theorem power_active_product_floor (w : ℕ → ℤ) {n M : ℕ}
    (hn : n ≠ 0) (hM : M ≠ 0) (hc : (2 ^ n).Coprime M)
    (he : deriv w (2 ^ n) = deriv w M) (hnz : deriv w M ≠ 0) :
    M ≤ n * (w 2).natAbs * activeProduct w M := by
  have hw : w 2 ≠ 0 := by
    intro hz
    rw [← he, deriv_two_pow w hn, hz] at hnz
    simp at hnz
  have hpos : 0 < n * (w 2).natAbs :=
    Nat.mul_pos (Nat.pos_of_ne_zero hn) (Int.natAbs_pos.mpr hw)
  calc
    M = (M / activeProduct w M) * activeProduct w M :=
      (Nat.div_mul_cancel (activeProduct_dvd hM)).symm
    _ ≤ (n * (w 2).natAbs) * activeProduct w M :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos (activeCofactor_dvd_power_weight w hn hM hc he))

#print axioms Erdos936.SparseDerivative.activeCofactor_dvd_power_weight
#print axioms Erdos936.SparseDerivative.power_active_product_floor

/-- Consecutive naturals are coprime, whichever of them is larger. -/
theorem adjacent_coprime {N M : ℕ} (h : M = N + 1 ∨ M + 1 = N) : N.Coprime M := by
  rcases h with h | h
  · rw [h, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  · rw [← h]
    exact ((Nat.coprime_self_add_right).mpr (Nat.coprime_one_right M)).symm

/-- Multiply out the sparse weight bound on consecutive values. -/
theorem adjacent_single_active_weight_floor (w : ℕ → ℤ) {N M q : ℕ} (hN : N ≠ 0)
    (hadj : M = N + 1 ∨ M + 1 = N) (hq : q ∈ M.primeFactors)
    (hw : ∀ p ∈ M.primeFactors, p ≠ q → w p = 0)
    (he : deriv w N = deriv w M) (hnz : deriv w M ≠ 0) :
    N ≤ (∏ p ∈ N.primeFactors, p) * (M.factorization q * (w q).natAbs) := by
  calc
    N = (∏ p ∈ N.primeFactors, p) * (N / (∏ p ∈ N.primeFactors, p)) :=
      (Nat.mul_div_cancel' (prod_primeFactors_dvd hN)).symm
    _ ≤ _ := Nat.mul_le_mul_left _
      (single_active_weight_floor w hN (adjacent_coprime hadj) hq hw he hnz)

/-- One-prime obstruction for either sign of the power-of-two problem. -/
theorem power_single_active_weight_floor (w : ℕ → ℤ) {n M q : ℕ} (hn : n ≠ 0)
    (hadj : M = 2 ^ n + 1 ∨ M + 1 = 2 ^ n) (hq : q ∈ M.primeFactors)
    (hw : ∀ p ∈ M.primeFactors, p ≠ q → w p = 0)
    (he : deriv w (2 ^ n) = deriv w M) (hnz : deriv w M ≠ 0) :
    2 ^ n ≤ 2 * (M.factorization q * (w q).natAbs) := by
  simpa only [Nat.primeFactors_prime_pow hn Nat.prime_two, Finset.prod_singleton] using
    adjacent_single_active_weight_floor w (pow_ne_zero _ (by decide)) hadj hq hw he hnz

lemma radical_factorial_le (n : ℕ) : (∏ p ∈ n.factorial.primeFactors, p) ≤ 4 ^ n := by
  have hd : (∏ p ∈ n.factorial.primeFactors, p) ∣ primorial n := by
    rw [primorial_eq_prod_primesLE, ← primeFactors_primorial]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpp, hpp.dvd_primorial_iff.mpr (hpp.dvd_factorial.mp hpd), primorial_ne_zero n⟩
  exact (Nat.le_of_dvd (primorial_pos n) hd).trans (primorial_le_four_pow n)

/-- One-prime obstruction for either sign of the factorial problem. -/
theorem factorial_single_active_weight_floor (w : ℕ → ℤ) {n M q : ℕ}
    (hadj : M = n.factorial + 1 ∨ M + 1 = n.factorial) (hq : q ∈ M.primeFactors)
    (hw : ∀ p ∈ M.primeFactors, p ≠ q → w p = 0)
    (he : deriv w n.factorial = deriv w M) (hnz : deriv w M ≠ 0) :
    n.factorial ≤ 4 ^ n * (M.factorization q * (w q).natAbs) :=
  (adjacent_single_active_weight_floor w (Nat.factorial_pos n).ne' hadj hq hw he hnz).trans
    (Nat.mul_le_mul_right _ (radical_factorial_le n))

#print axioms Erdos936.SparseDerivative.adjacent_single_active_weight_floor
#print axioms Erdos936.SparseDerivative.power_single_active_weight_floor
#print axioms Erdos936.SparseDerivative.factorial_single_active_weight_floor

end Erdos936.SparseDerivative
