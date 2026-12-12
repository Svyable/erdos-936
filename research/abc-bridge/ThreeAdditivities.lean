import SparseDerivative
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Three even-power additivity constraints

Weights are supported on the primes of a primitive triple a+b=c.
We extend the power-sum test of Hu–Luan, arXiv:2612.12300v2, Theorem 9.7:
allow a weight at 2 and use the three exponents 2, 4, 6.
-/

open scoped BigOperators

namespace Erdos936.SparseDerivative

lemma deriv_pow_mul (w : ℕ → ℤ) (m j : ℕ) (hj : j ≠ 0) :
    (m : ℤ) * deriv w (m ^ j) = (j : ℤ) * (m : ℤ) ^ j * deriv w m := by
  simp only [deriv, Nat.primeFactors_pow m hj, Finset.mul_sum, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hquot : (m ^ j) / p = m ^ (j - 1) * (m / p) := by
    rw [show m ^ j = m ^ (j - 1) * m by rw [← pow_succ]; congr 1; omega]
    exact Nat.mul_div_assoc _ hd
  have hpow : (m : ℤ) ^ j = (m : ℤ) ^ (j - 1) * m := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hquot, Nat.cast_mul, Nat.cast_pow, hpow]
  ring

/-- An odd active prime of a primitive triple cannot divide a positive power sum. -/
lemma common_prime_power_sum {a b c p j : ℕ} (habc : a + b = c) (hcop : a.Coprime b)
    (hp : p.Prime) (hj : j ≠ 0) (hprod : p ∣ a * b * c) (hs : p ∣ a ^ j + c ^ j) :
    p = 2 := by
  have hn : ¬ (p ∣ a ∧ p ∣ b) := by
    rintro ⟨ha, hb⟩
    have hd := Nat.dvd_gcd ha hb
    rw [hcop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hac : p ∣ a ↔ p ∣ c := by
    constructor
    · intro ha
      exact hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (ha.trans (dvd_pow_self a hj))).mpr hs)
    · intro hc
      exact hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (hc.trans (dvd_pow_self c hj))).mpr hs)
  have hna : ¬ p ∣ a := by
    intro ha
    have hsum : p ∣ a+b := by rw [habc]; exact hac.mp ha
    exact hn ⟨ha, (Nat.dvd_add_iff_right ha).mpr hsum⟩
  have hb : p ∣ b := by
    rcases hp.dvd_mul.mp hprod with h | h
    · exact (hp.dvd_mul.mp h).resolve_left hna
    · exact False.elim (hna (hac.mpr h))
  have hca : c ≡ a [MOD p] := by
    rw [← habc]
    simpa using (Nat.ModEq.refl a).add (Nat.modEq_zero_iff_dvd.mpr hb)
  have hmod : a ^ j + c ^ j ≡ a ^ j + a ^ j [MOD p] :=
    (Nat.ModEq.refl _).add (hca.pow j)
  have ht : p ∣ 2 * a ^ j := by
    rw [two_mul]
    exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hs))
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((hp.dvd_mul.mp ht).resolve_right fun ha => hna (hp.dvd_of_dvd_pow ha))

private lemma sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  have ha : a % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : a % 4 % 2 = a % 2 := Nat.mod_mod_of_dvd _ (by decide)
  rw [← h2, Nat.pow_mod]
  interval_cases a % 4 <;> decide

private lemma even_pow_mod_four (a k : ℕ) (hk : k ≠ 0) :
    a ^ (2 * k) % 4 = a % 2 := by
  rw [pow_mul, Nat.pow_mod, sq_mod_four]
  have hk2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases a % 2
  · simp [zero_pow hk]
  · simp

private lemma odd_sq_mod_eight (a : ℕ) (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have h8 : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : a % 8 % 2 = 1 := (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)).trans ha
  rw [Nat.pow_mod]
  interval_cases a % 8 <;> first | decide | omega

/-- Exact residue modulo four, depending on the middle summand's parity. -/
lemma even_power_sum_mod_four {a b c k : ℕ} (habc : a + b = c) (hcop : a.Coprime b)
    (hk : k ≠ 0) : (a ^ (2 * k) + c ^ (2 * k)) % 4 = if 2 ∣ b then 2 else 1 := by
  have hne : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha, hb⟩
    have hd := Nat.dvd_gcd ha hb
    rw [hcop.gcd_eq_one] at hd
    omega
  rw [Nat.add_mod, even_pow_mod_four _ _ hk, even_pow_mod_four _ _ hk]
  by_cases hb : 2 ∣ b <;> simp only [hb, ite_true, ite_false] <;> omega

private lemma small_det_odd {a c : ℕ} (ha : a % 2 = 1) (hc : c % 2 = 1) :
    4 * ((a : ℤ) ^ 2) * ((c : ℤ) ^ 2) - ((a : ℤ) ^ 2) ^ 2 - ((c : ℤ) ^ 2) ^ 2 ≠ 0 := by
  intro h
  have he : 4 * (a ^ 2) * (c ^ 2) = (a ^ 2) ^ 2 + (c ^ 2) ^ 2 := by
    have hh : 4 * (a : ℤ) ^ 2 * (c : ℤ) ^ 2 = ((a : ℤ) ^ 2) ^ 2 + ((c : ℤ) ^ 2) ^ 2 := by
      omega
    exact_mod_cast hh
  have h₁ := odd_sq_mod_eight a ha
  have h₂ := odd_sq_mod_eight c hc
  have eq := congrArg (· % 8) he
  rw [Nat.mul_mod (4 * a ^ 2) (c ^ 2), Nat.mul_mod 4 (a ^ 2), h₁, h₂,
      Nat.add_mod, Nat.pow_mod (a ^ 2), Nat.pow_mod (c ^ 2), h₁, h₂] at eq
  norm_num at eq

/-- On even powers, the only possible contribution from a prime of the
original triple is the single copy of 2. -/
lemma deriv_even_power_sum (w : ℕ → ℤ) {a b c k : ℕ} (habc : a + b = c)
    (hcop : a.Coprime b) (hk : k ≠ 0) (hw : ∀ p, ¬ p ∣ a * b * c → w p = 0) :
    2 * deriv w (a ^ (2 * k) + c ^ (2 * k)) =
      ((a ^ (2 * k) + c ^ (2 * k) : ℕ) : ℤ) * (if 2 ∣ b then w 2 else 0) := by
  set S := a ^ (2 * k) + c ^ (2 * k)
  have hs := even_power_sum_mod_four habc hcop hk
  change S % 4 = _ at hs
  have hz : ∀ p ∈ S.primeFactors, p ≠ 2 → w p = 0 := by
    intro p hp hne
    apply hw p
    intro hd
    exact hne (common_prime_power_sum habc hcop (Nat.prime_of_mem_primeFactors hp)
      (show 2*k ≠ 0 by omega) hd (Nat.dvd_of_mem_primeFactors hp))
  by_cases hb : 2 ∣ b
  · simp only [hb, ite_true] at hs ⊢
    have hs0 : S ≠ 0 := by omega
    have hd : 2 ∣ S := by omega
    have hp : 2 ∈ S.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hs0⟩
    have hv : S.factorization 2 = 1 := by
      have hp1 := Nat.prime_two.factorization_pos_of_dvd hs0 hd
      have hp2 : ¬ 2 ^ 2 ∣ S := by norm_num; omega
      rw [Nat.prime_two.pow_dvd_iff_le_factorization hs0] at hp2
      omega
    have hdiv : (2 : ℤ) * ((S / 2 : ℕ) : ℤ) = (S : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    rw [deriv_of_single w hp hz, hv, mul_one, ← mul_assoc, hdiv]
  · simp only [hb, ite_false, mul_zero] at hs ⊢
    have hzero : deriv w S = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hne : p ≠ 2 := by
        rintro rfl
        have hd := Nat.dvd_of_mem_primeFactors hp
        omega
      simp [hz p hp hne]
    rw [hzero, mul_zero]

private lemma moments_at (w : ℕ → ℤ) {a b c k : ℕ} (habc : a + b = c)
    (hcop : a.Coprime b) (hk : k ≠ 0) (hw : ∀ p, ¬ p ∣ a * b * c → w p = 0)
    (hadd : deriv w (a ^ (2 * k) + c ^ (2 * k)) =
      deriv w (a ^ (2 * k)) + deriv w (c ^ (2 * k))) :
    4 * (k : ℤ) * (((a : ℤ)^2)^k * ((c : ℤ) * deriv w a) +
      ((c : ℤ)^2)^k * ((a : ℤ) * deriv w c)) =
      ((a : ℤ) * (c : ℤ) * (if 2 ∣ b then w 2 else 0)) *
      (((a : ℤ)^2)^k + ((c : ℤ)^2)^k) := by
  have hs := deriv_even_power_sum w habc hcop hk hw
  rw [hadd] at hs
  push_cast at hs
  have ha := deriv_pow_mul w a (2 * k) (by omega)
  have hc := deriv_pow_mul w c (2 * k) (by omega)
  push_cast at ha hc
  simp only [pow_mul] at hs ha hc
  linear_combination (a : ℤ) * (c : ℤ) * hs - 2 * (c : ℤ) * ha - 2 * (a : ℤ) * hc

private lemma moments_det (x y U V t : ℤ)
    (h1 : 4 * (x * U + y * V) = t * (x + y))
    (h2 : 8 * (x ^ 2 * U + y ^ 2 * V) = t * (x ^ 2 + y ^ 2))
    (h3 : 12 * (x ^ 3 * U + y ^ 3 * V) = t * (x ^ 3 + y ^ 3)) :
    t * (x + y) * (4*x*y - x^2 - y^2) = 0 := by
  linear_combination -2*h3 + 3*(x+y)*h2 - 6*x*y*h1

/-- Three exact even-power additivities with no new prime coordinates force
the derivatives of the first and last terms to vanish. The weight at 2 is
unrestricted. -/
theorem three_additivities_force_zero (w : ℕ → ℤ) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a+b=c) (hcop : a.Coprime b)
    (hw : ∀ p, ¬ p ∣ a*b*c → w p = 0)
    (h2 : deriv w (a^2+c^2) = deriv w (a^2)+deriv w (c^2))
    (h4 : deriv w (a^4+c^4) = deriv w (a^4)+deriv w (c^4))
    (h6 : deriv w (a^6+c^6) = deriv w (a^6)+deriv w (c^6)) :
    deriv w a = 0 ∧ deriv w c = 0 := by
  let x : ℤ := (a : ℤ)^2
  let y : ℤ := (c : ℤ)^2
  let U : ℤ := (c : ℤ) * deriv w a
  let V : ℤ := (a : ℤ) * deriv w c
  let t : ℤ := (a : ℤ) * (c : ℤ) * (if 2 ∣ b then w 2 else 0)
  have hA : 4 * (x * U + y * V) = t * (x + y) := by
    simpa [x,y,U,V,t] using moments_at w habc hcop (k:=1) (by decide) hw h2
  have hB : 8 * (x ^ 2 * U + y ^ 2 * V) = t * (x ^ 2 + y ^ 2) := by
    convert moments_at w habc hcop (k:=2) (by decide) hw h4 using 1; simp [x,y,U,V]
  have hC : 12 * (x ^ 3 * U + y ^ 3 * V) = t * (x ^ 3 + y ^ 3) := by
    convert moments_at w habc hcop (k:=3) (by decide) hw h6 using 1; simp [x,y,U,V]
  have haZ : 0 < (a : ℤ) := by exact_mod_cast ha
  have hacZ : (a : ℤ) < c := by exact_mod_cast (show a < c by omega)
  have hcZ : 0 < (c : ℤ) := lt_trans haZ hacZ
  have hx : 0 < x := pow_pos haZ _
  have hy : 0 < y := pow_pos hcZ _
  have hxy : x < y := by
    dsimp [x,y]
    exact pow_lt_pow_left₀ hacZ haZ.le (by decide)
  have ht : t = 0 := by
    by_cases hb2 : 2 ∣ b
    · have hna : ¬ 2 ∣ a := by
        intro hd
        have hh := Nat.dvd_gcd hd hb2
        rw [hcop.gcd_eq_one] at hh
        omega
      have hnc : c % 2 = 1 := by omega
      have hd := small_det_odd (a:=a) (c:=c) (by omega) hnc
      have hdet := moments_det x y U V t hA hB hC
      exact ((mul_eq_zero.mp hdet).resolve_right hd |> mul_eq_zero.mp).resolve_right
        (ne_of_gt (add_pos hx hy))
    · simp [t,hb2]
  rw [ht, zero_mul] at hA hB
  have hA' : x * U + y * V = 0 := by omega
  have hB' : x ^ 2 * U + y ^ 2 * V = 0 := by omega
  have hUx : x * (y-x) * U = 0 := by linear_combination y*hA' - hB'
  have hU : U = 0 := (mul_eq_zero.mp hUx).resolve_left
    (ne_of_gt (mul_pos hx (sub_pos.mpr hxy)))
  rw [hU, mul_zero, zero_add] at hA'
  have hV : V = 0 := (mul_eq_zero.mp hA').resolve_left (ne_of_gt hy)
  exact ⟨(mul_eq_zero.mp hU).resolve_left (ne_of_gt hcZ),
    (mul_eq_zero.mp hV).resolve_left (ne_of_gt haZ)⟩

/-- The original triple's additivity then forces the remaining derivative
and the Wronskian to vanish. -/
theorem three_additivities_kill_wronskian (w : ℕ → ℤ) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a+b=c) (hcop : a.Coprime b)
    (hw : ∀ p, ¬ p ∣ a*b*c → w p = 0)
    (h2 : deriv w (a^2+c^2) = deriv w (a^2)+deriv w (c^2))
    (h4 : deriv w (a^4+c^4) = deriv w (a^4)+deriv w (c^4))
    (h6 : deriv w (a^6+c^6) = deriv w (a^6)+deriv w (c^6))
    (hadd : deriv w a + deriv w b = deriv w c) :
    deriv w b = 0 ∧ (a : ℤ) * deriv w c - (c : ℤ) * deriv w a = 0 := by
  obtain ⟨hA,hC⟩ := three_additivities_force_zero w ha hb habc hcop hw h2 h4 h6
  simp [hA,hC] at hadd ⊢
  exact hadd

#print axioms Erdos936.SparseDerivative.deriv_pow_mul
#print axioms Erdos936.SparseDerivative.common_prime_power_sum
#print axioms Erdos936.SparseDerivative.deriv_even_power_sum
#print axioms Erdos936.SparseDerivative.three_additivities_force_zero
#print axioms Erdos936.SparseDerivative.three_additivities_kill_wronskian

private def boundaryWeights (p : ℕ) : ℤ :=
  if p = 2 then 21120 else if p = 3 then -76904 else
  if p = 5 then 110363 else if p = 11 then 19915 else 0

private lemma boundary_supported : ∀ p, ¬ p ∣ (5:ℕ)*6*11 → boundaryWeights p = 0 := by
  intro p hp
  unfold boundaryWeights
  split_ifs with h₂ h₃ h₅ h₁₁
  · subst p; norm_num at hp
  · subst p; norm_num at hp
  · subst p; norm_num at hp
  · subst p; norm_num at hp
  · rfl

private lemma boundary_vals :
    deriv boundaryWeights 5 = 110363 ∧ deriv boundaryWeights 6 = -90448 ∧
      deriv boundaryWeights 11 = 19915 := by decide +kernel

private lemma boundary_even_residual (k : ℕ) (hk : k ≠ 0) :
    110 * (deriv boundaryWeights ((5:ℕ)^(2*k)+11^(2*k)) -
        deriv boundaryWeights (5^(2*k)) - deriv boundaryWeights (11^(2*k))) =
      (55*21120) * ((5:ℤ)^(2*k)+11^(2*k)) -
        22 * (2*(k:ℤ)) * (5:ℤ)^(2*k) * 110363 -
        10 * (2*(k:ℤ)) * (11:ℤ)^(2*k) * 19915 := by
  have hs := deriv_even_power_sum boundaryWeights (a:=5) (b:=6) (c:=11)
    (by decide) (by decide) hk boundary_supported
  have h5 := deriv_pow_mul boundaryWeights 5 (2*k) (by omega)
  have h11 := deriv_pow_mul boundaryWeights 11 (2*k) (by omega)
  rw [boundary_vals.1] at h5
  rw [boundary_vals.2.2] at h11
  push_cast at hs h5 h11
  norm_num [boundaryWeights] at hs h5 h11
  linear_combination 55*hs - 22*h5 - 10*h11

/-- Two of the three constraints really can hold with a nonzero Wronskian. -/
theorem two_additivities_boundary :
    ∃ w : ℕ → ℤ, (∀ p, ¬ p ∣ (5:ℕ)*6*11 → w p = 0) ∧
      deriv w 5 + deriv w 6 = deriv w 11 ∧
      deriv w (5^2+11^2) = deriv w (5^2)+deriv w (11^2) ∧
      deriv w (5^4+11^4) = deriv w (5^4)+deriv w (11^4) ∧
      5 * deriv w 11 - 11 * deriv w 5 = -1114418 ∧
      deriv w (5^6)+deriv w (11^6)-deriv w (5^6+11^6) = 2440606080 := by
  refine ⟨boundaryWeights,boundary_supported,?_,?_,?_,?_,?_⟩
  · rw [boundary_vals.1, boundary_vals.2.1, boundary_vals.2.2]
    decide
  · have h := boundary_even_residual 1 (by decide)
    change 110 * (deriv boundaryWeights (5^2+11^2) -
      deriv boundaryWeights (5^2) - deriv boundaryWeights (11^2)) = 0 at h
    omega
  · have h := boundary_even_residual 2 (by decide)
    change 110 * (deriv boundaryWeights (5^4+11^4) -
      deriv boundaryWeights (5^4) - deriv boundaryWeights (11^4)) = 0 at h
    omega
  · rw [boundary_vals.1, boundary_vals.2.2]
    decide
  · have h := boundary_even_residual 3 (by decide)
    change 110 * (deriv boundaryWeights (5^6+11^6) -
      deriv boundaryWeights (5^6) - deriv boundaryWeights (11^6)) = -268466668800 at h
    omega

#print axioms Erdos936.SparseDerivative.two_additivities_boundary

end Erdos936.SparseDerivative
