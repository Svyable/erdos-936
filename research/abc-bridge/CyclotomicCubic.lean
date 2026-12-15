import LargestPrimeDescent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Cyclotomic cubic obstruction at arbitrary prime-power divisors

The main implication uses the square-repunit exclusion explicitly as a
hypothesis. Ljunggren's classical classification supplies it in ordinary
mathematics; a Lean formalization of that classification is not imported.
The layer witness itself, including orders, coprimality and cube transfer,
is independent of any number-theoretic conjecture.
-/

namespace Erdos936.CyclotomicCubic
open Erdos936.LargestPrimeDescent
open scoped BigOperators

/-- The new layer of the prime-power exponent p^(k+1). -/
def layer (p k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p, (2^(p^k))^i

def Nonsquare (m : ℕ) : Prop := ¬ ∃ y : ℕ, m = y^2

private theorem mersenne_ne_zero {n : ℕ} (hn : n ≠ 0) :
    2^n-1 ≠ 0 := by
  have h := Nat.lt_two_pow_self (n := n)
  omega

theorem layer_mul_old (p k : ℕ) :
    layer p k * (2^(p^k)-1) = 2^(p^(k+1))-1 := by
  unfold layer
  rw [pow_succ p k, pow_mul]
  exact geom_sum_mul_of_one_le Nat.one_le_two_pow p

private theorem layer_ne_zero {p k : ℕ} (hp : p.Prime) : layer p k ≠ 0 := by
  intro h
  have H := layer_mul_old p k
  rw [h,zero_mul] at H
  exact mersenne_ne_zero (pow_ne_zero _ hp.ne_zero) H.symm

/-- The new layer shares no prime with the preceding Mersenne value. -/
theorem layer_prime_not_old {p k q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqd : q ∣ layer p k) : ¬ q ∣ 2^(p^k)-1 := by
  intro hold
  have hgt := prime_factor_gt_base hp hq hold
  have hmod : 1 ≡ 2^(p^k) [MOD q] :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hold
  have hc := (ZMod.natCast_eq_natCast_iff 1 (2^(p^k)) q).mpr hmod
  have hx : (2 : ZMod q)^(p^k) = 1 := by simpa using hc.symm
  have hs : (layer p k : ZMod q) = (p : ZMod q) := by
    simp [layer,hx]
  have hz := (ZMod.natCast_eq_zero_iff (layer p k) q).mpr hqd
  rw [hs] at hz
  have hqp := (ZMod.natCast_eq_zero_iff p q).mp hz
  exact (ne_of_gt hgt) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)

/-- In particular the new layer is coprime to the preceding value. -/
theorem layer_coprime_old {p k : ℕ} (hp : p.Prime) :
    (layer p k).Coprime (2^(p^k)-1) := by
  apply Nat.coprime_of_dvd'
  intro q hq hqd hold
  exact False.elim (layer_prime_not_old hp hq hqd hold)

/-- Every prime factor of the layer has full prime-power order; the
divisibility formulation here suffices for every subsequent argument. -/
theorem layer_order_dvd_pred {p k q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqd : q ∣ layer p k) : p^(k+1) ∣ q-1 := by
  have hnew : q ∣ 2^(p^(k+1))-1 := by
    rw [← layer_mul_old]
    exact dvd_mul_of_dvd_left hqd _
  have hgt := prime_factor_gt_base hp hq hnew
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hc : (2:ℕ).Coprime q :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hf : q ∣ 2^(q-1)-1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hc).symm
  have hG := Nat.dvd_gcd hnew hf
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hG
  have hnot : ¬ Nat.gcd (p^(k+1)) (q-1) ∣ p^k := by
    intro hd
    exact layer_prime_not_old hp hq hqd
      (hG.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd))
  have he := Nat.eq_prime_pow_of_dvd_least_prime_pow hp hnot
    (Nat.gcd_dvd_left (p^(k+1)) (q-1))
  rw [← he]
  exact Nat.gcd_dvd_right _ _

theorem layer_prime_gt_order {p k q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqd : q ∣ layer p k) : p^(k+1) < q := by
  have hpos : 0 < q-1 := by have := hq.two_le; omega
  have h : p^(k+1) ≤ q-1 := Nat.le_of_dvd hpos (layer_order_dvd_pred hp hq hqd)
  exact lt_of_le_of_lt h (by have := hq.two_le; omega)

/-- Powerful numbers that are not squares must contain a prime cube. -/
theorem powerful_nonsquare_cube {m : ℕ} (hm : m ≠ 0)
    (hpow : m.Powerful) (hs : Nonsquare m) :
    ∃ q : ℕ, q.Prime ∧ q^3 ∣ m := by
  classical
  by_contra! hbad
  apply hs
  refine ⟨∏ q ∈ m.primeFactors,q, ?_⟩
  calc
    m = ∏ q ∈ m.primeFactors, q^m.factorization q :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ q ∈ m.primeFactors, q^2 := by
      apply Finset.prod_congr rfl
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      have h₂ := (hp.pow_dvd_iff_le_factorization hm).mp (hpow q hq)
      have h₃ : ¬ 3 ≤ m.factorization q :=
        fun he => hbad q hp ((hp.pow_dvd_iff_le_factorization hm).mpr he)
      rw [show m.factorization q = 2 by omega]
    _ = (∏ q ∈ m.primeFactors,q)^2 := by rw [Finset.prod_pow]

/-- This descends to ANY prime-power divisor exceeding the support, not
merely a power of the largest prime of the exponent. -/
theorem layer_powerful_of_support_bound {n p k : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hd : p^(k+1) ∣ n)
    (hbound : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p^(k+1))
    (h : (2^n-1).Powerful) : (layer p k).Powerful := by
  obtain ⟨t,ht⟩ := hd
  intro q hq
  obtain ⟨hqP,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hgt := layer_prime_gt_order hp hqP hqd
  have hnot : ¬ q ∣ t := by
    intro hqt
    have hqn : q ∣ n := by rw [ht]; exact dvd_mul_of_dvd_right hqt _
    exact (not_lt_of_ge (hbound q hqP hqn)) hgt
  have hnew : q ∣ 2^(p^(k+1))-1 := by
    rw [← layer_mul_old]
    exact dvd_mul_of_dvd_left hqd _
  have hqn : q ∣ 2^n-1 :=
    hnew.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ⟨t,ht⟩)
  have hs := h q (Nat.mem_primeFactors.mpr ⟨hqP,hqn,mersenne_ne_zero hn⟩)
  rw [ht] at hs
  have hs' := square_transport hqP (pow_ne_zero _ hp.ne_zero) hnew hnot hs
  rw [← layer_mul_old] at hs'
  have hc : (q^2).Coprime (2^(p^k)-1) :=
    (hqP.coprime_iff_not_dvd.mpr (layer_prime_not_old hp hqP hqd)).pow_left 2
  exact hc.dvd_of_dvd_mul_right hs'

/-- Frontier witness: a sufficiently high nonsquare layer forces a
cubic Wieferich prime larger than that entire prime-power exponent. -/
theorem layer_cubic_witness {n p k : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hd : p^(k+1) ∣ n)
    (hbound : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p^(k+1))
    (h : (2^n-1).Powerful) (hs : Nonsquare (layer p k)) :
    ∃ q : ℕ, q.Prime ∧ p^(k+1) < q ∧ p^(k+1) ∣ q-1 ∧
      q^3 ∣ layer p k ∧ q^3 ∣ 2^(q-1)-1 := by
  obtain ⟨q,hq,hcube⟩ := powerful_nonsquare_cube (layer_ne_zero hp)
    (layer_powerful_of_support_bound hn hp hd hbound h) hs
  have hqd : q ∣ layer p k := (dvd_pow_self q (by decide : 3 ≠ 0)).trans hcube
  have ho := layer_order_dvd_pred hp hq hqd
  have hC : q^3 ∣ 2^(p^(k+1))-1 := by
    rw [← layer_mul_old]
    exact dvd_mul_of_dvd_left hcube _
  exact ⟨q,hq,layer_prime_gt_order hp hq hqd,ho,hcube,
    hC.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ho)⟩

private theorem square_gap {m x : ℕ} (hl : x^2 < m) (hu : m < (x+1)^2) :
    Nonsquare m := by
  rintro ⟨y,hy⟩
  rw [hy] at hl hu
  have hxy : x < y := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hl
  exact (not_lt_of_ge (Nat.pow_le_pow_left (show x+1 ≤ y by omega) 2)) hu

/-- Integer-only square-gap certificate for a truncated rational square
root. If S/D lies strictly between two integers and the scaled value
lies between S^2 and (S+1)^2, the original integer is not square. -/
theorem scaled_square_gap {m A D S : ℕ}
    (hlo : D*A < S) (hhi : S < D*(A+1))
    (hl : S^2 ≤ D^2*m) (hu : D^2*m < (S+1)^2) :
    Nonsquare m := by
  rintro ⟨y,hy⟩
  have he : D^2*m = (D*y)^2 := by rw [hy]; ring
  rw [he] at hl hu
  have h1 : S ≤ D*y := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hl
  have h2 : D*y < S+1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hu
  have hY : D*y = S := by omega
  have hA : A < y := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D h
    omega
  have hB : y < A+1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D h
    omega
  omega

/-- An entirely elementary square-gap certificate for the 2-adic ray. -/
theorem two_layer_nonsquare (k : ℕ) : Nonsquare (layer 2 k) := by
  cases k with
  | zero =>
    apply square_gap (x:=1) <;> decide
  | succ k =>
    let x : ℕ := 2^(2^k)
    have hx : 0 < x := by dsimp [x]; positivity
    have hv : layer 2 (k+1) = x^2+1 := by
      have he : (2 : ℕ)^(2^(k+1)) = x^2 := by
        dsimp [x]
        rw [pow_succ 2 k,pow_mul]
      simp [layer, Finset.sum_range_succ, he]; ring
    apply square_gap (x:=x)
    · rw [hv]; omega
    · rw [hv]; nlinarith

/-- An entirely elementary square-gap certificate for the 3-adic ray. -/
theorem three_layer_nonsquare (k : ℕ) : Nonsquare (layer 3 k) := by
  let x : ℕ := 2^(3^k)
  have hx : 0 < x := by dsimp [x]; positivity
  have hv : layer 3 k = x^2+x+1 := by
    simp [layer, Finset.sum_range_succ,x]; ring
  apply square_gap (x:=x)
  · rw [hv]; omega
  · rw [hv]; nlinarith

/-- Exact finite bound for the minus branch, assuming a bound on cubic
Wieferich primes and the classical nonsquare-repunit input. The latter is
a named premise, not an imported or hidden proof. -/
theorem exponent_dvd_factorial_of_bounded_cubic (B : ℕ) (_hB : 2 ≤ B)
    (hc : ∀ q : ℕ, q.Prime → B < q → ¬ q^3 ∣ 2^(q-1)-1)
    (hNS : ∀ p k : ℕ, p.Prime → Nonsquare (layer p k))
    {n : ℕ} (hn : 1 < n) (h : (2^n-1).Powerful) : n ∣ B.factorial := by
  obtain ⟨P,hP,hPd,hmax⟩ := exists_largest_prime hn
  have hn0 : n ≠ 0 := by omega
  have hPB : P ≤ B := by
    by_contra! hgt
    obtain ⟨q,hq,hqgt,_,_,hqC⟩ := layer_cubic_witness (p:=P) (k:=0) hn0 hP
      (by simpa using hPd) (by simpa using hmax) h (hNS P 0 hP)
    have hqgt' : P < q := by simpa using hqgt
    exact hc q hq (hgt.trans hqgt') hqC
  apply (Nat.dvd_iff_prime_pow_dvd_dvd B.factorial n).mpr
  intro p j hp hj
  cases j with
  | zero => simp
  | succ k =>
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    by_contra! hgt
    obtain ⟨q,hq,hqgt,_,_,hqC⟩ := layer_cubic_witness hn0 hp hj
      (fun r hr hrd => (hmax r hr hrd).trans (hPB.trans hgt.le)) h (hNS p k hp)
    exact hc q hq (hgt.trans hqgt) hqC

#print axioms layer_mul_old
#print axioms layer_prime_not_old
#print axioms layer_coprime_old
#print axioms layer_order_dvd_pred
#print axioms layer_prime_gt_order
#print axioms powerful_nonsquare_cube
#print axioms layer_powerful_of_support_bound
#print axioms layer_cubic_witness
#print axioms scaled_square_gap
#print axioms two_layer_nonsquare
#print axioms three_layer_nonsquare
#print axioms exponent_dvd_factorial_of_bounded_cubic
end Erdos936.CyclotomicCubic
