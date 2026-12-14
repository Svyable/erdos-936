import PrimitiveGap
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Base-two Bang--Zsigmondy, specialized to the verified local
cyclotomic factorization and valuation lemmas.

The norm comparison follows the classical cyclotomic proof idea also
used in ATLAS MathlibExt/NumberTheory/BangZsigmondy.lean
(blob 2f3f3425129bfb6904594f87122d1a735766a887). This specialized
proof is independently implemented; no ATLAS code or theorem is imported.
-/

namespace Erdos936.PrimitiveGap
open Erdos936.CompositePacking Erdos936.FullDivisorPacking
open Finset
open scoped BigOperators

private theorem real_eval_cast (d : ℕ) :
    (C d : ℝ) = Polynomial.eval (2:ℝ) (Polynomial.cyclotomic d ℝ) := by
  have h := congrArg (Int.castRingHom ℝ) (cast_C d)
  rw [← Polynomial.eval_map_apply,Polynomial.map_cyclotomic] at h
  simpa using h

private theorem eval_norm_product {d : ℕ} (hd : d ≠ 0) (x : ℝ) :
    (Polynomial.eval x (Polynomial.cyclotomic d ℝ))^2 =
      ∏ z ∈ primitiveRoots d ℂ, ‖(x:ℂ)-z‖^2 := by
  have h : ((Polynomial.eval x (Polynomial.cyclotomic d ℝ) : ℝ):ℂ) =
      ∏ z ∈ primitiveRoots d ℂ, ((x:ℂ)-z) := by
    change Complex.ofRealHom (Polynomial.eval x (Polynomial.cyclotomic d ℝ)) = _
    rw [← Polynomial.eval_map_apply,Polynomial.map_cyclotomic,
      Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd),
      Polynomial.eval_prod]
    simp
  have he := congrArg (fun z : ℂ => ‖z‖^2) h
  simpa [Complex.norm_real,sq_abs,norm_prod,Finset.prod_pow] using he

private theorem norm_relation (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(2:ℂ)-z‖^2 = 1 + 2*‖(1:ℂ)-z‖^2 := by
  have h := congrArg (fun r : ℝ => r^2) hz
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  norm_num
  nlinarith

/-- For non-prime-power indices, a uniform norm lower bound is
enough to rule out the largest-prime-only cyclotomic value. -/
theorem norm_lower_nonprimepower {d : ℕ} (hd : d ≠ 0)
    (hnpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p^k ≠ d) :
    3^d.totient ≤ (C d)^2 := by
  have h1 := eval_norm_product hd 1
  rw [Polynomial.eval_one_cyclotomic_not_prime_pow hnpp] at h1
  have hprod1 : (∏ z ∈ primitiveRoots d ℂ, ‖(1:ℂ)-z‖^2) = 1 := by
    simpa using h1.symm
  have h2 := eval_norm_product hd 2
  rw [← real_eval_cast] at h2
  norm_num at h2
  have hle (z : ℂ) (hz : z ∈ primitiveRoots d ℂ) :
      (27:ℝ)*(‖(1:ℂ)-z‖^2)^2 ≤ (‖(2:ℂ)-z‖^2)^3 := by
    have hu := ((mem_primitiveRoots (Nat.pos_of_ne_zero hd)).mp hz).norm'_eq_one hd
    rw [norm_relation z hu]
    let a := ‖(1:ℂ)-z‖^2
    change (27:ℝ)*a^2 ≤ (1+2*a)^3
    have ha : 0 ≤ a := sq_nonneg _
    have he : (0:ℝ) ≤ (a-1)^2*(8*a+1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  have h := Finset.prod_le_prod₀
    (fun z _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 27) (sq_nonneg (‖(1:ℂ)-z‖^2)))
    hle
  rw [Finset.prod_mul_distrib,Finset.prod_const,Complex.card_primitiveRoots,
    Finset.prod_pow,hprod1,one_pow,mul_one,Finset.prod_pow,← h2] at h
  have h27 : (27:ℝ)^d.totient = ((3:ℝ)^d.totient)^3 := by
    rw [show (27:ℝ) = 3^3 by norm_num,← pow_mul,← pow_mul,mul_comm]
  rw [h27] at h
  have hr := le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0)
    (sq_nonneg (C d:ℝ)) h
  exact_mod_cast hr

private theorem square_lt_three_pow {q : ℕ} (hq : 5 ≤ q) :
    q^2 < 3^(q-1) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, q=5+k := ⟨q-5,by omega⟩
  clear hq
  induction k with
  | zero => decide
  | succ k ih =>
    have he : 5+(k+1)-1 = (5+k-1)+1 := by omega
    rw [he,pow_succ]
    have hstep : (5+(k+1))^2 ≤ 3*(5+k)^2 := by
      nlinarith [Nat.zero_le k,Nat.zero_le (k^2)]
    exact hstep.trans_lt (calc
      3 * (5+k)^2 < 3 * 3^(5+k-1) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 3)
      _ = 3^(5+k-1+1) := by rw [pow_succ, Nat.mul_comm 3])

/-- Complete base-two primitive divisor theorem, with the classical
exception d=6 and no unproved existence premise. -/
theorem base_two_primitive : BaseTwoPrimitive := by
  intro d hd hd6
  by_contra! hno
  obtain ⟨q,hq,hqd,hC,_⟩ := nonprimitive_layer_is_prime hd hno
  have hqc : q ∣ C d := by rw [hC]
  have hnp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p^k ≠ d := by
    intro p hp k he
    have hk : k ≠ 0 := by intro h; rw [h,pow_zero] at he; omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ,k=j+1 := ⟨k-1,by omega⟩
    have hP : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (he.symm ▸ hqd))
    have hdiv : q ∣ Erdos936.CyclotomicCubic.layer p j := by
      rw [← C_prime_power hp,he]
      exact hqc
    have hgt := Erdos936.CyclotomicCubic.layer_prime_gt_order hp hq hdiv
    have hle : p ≤ p^(j+1) :=
      Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
    omega
  have hlow := norm_lower_nonprimepower (by omega : d ≠ 0) hnp
  rw [hC] at hlow
  clear hC
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have hz := (ZMod.natCast_eq_zero_iff (C d) 2).mpr hqc
    rw [eval_cast_C] at hz
    have h2 : (2:ZMod 2)=0 := by decide
    rw [h2,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.cyclotomic_coeff_zero _ hd] at hz
    exact one_ne_zero hz
  have hqt : q-1 ≤ d.totient := by
    have h := Nat.totient_dvd_of_dvd hqd
    rw [Nat.totient_prime hq] at h
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h
  by_cases h5 : 5 ≤ q
  · have h := square_lt_three_pow h5
    have hpow : (3:ℕ)^(q-1) ≤ 3^d.totient :=
      Nat.pow_le_pow_right (by decide) hqt
    omega
  · have hq3 : q=3 := by
      have h2 := hq.two_le
      interval_cases q <;> norm_num at *
    subst q
    have horder : orderOf (2:ZMod 3) = 2 := by
      have he : (2:ZMod 3)^2 = 1 := by decide
      have hh := orderOf_dvd_of_pow_eq_one he
      rcases (Nat.dvd_prime Nat.prime_two).mp hh with h|h
      · exact False.elim ((by decide : (2:ZMod 3) ≠ 1) (orderOf_eq_one_iff.mp h))
      · exact h
    have hfac := full_order_factorization hq (by omega : d ≠ 0) hqc
    rw [horder] at hfac
    have hv : 0 < d.factorization 3 := hq.factorization_pos_of_dvd (by omega) hqd
    have hv2 : 2 ≤ d.factorization 3 := by
      by_contra! h
      have he : d.factorization 3 = 1 := by omega
      apply hd6
      rw [hfac,he]
      decide
    have h18 : 18 ∣ d := by
      rw [hfac,show (18:ℕ) = 3^2*2 by decide]
      exact Nat.mul_dvd_mul (pow_dvd_pow 3 hv2) dvd_rfl
    have hphi : 6 ≤ d.totient := by
      have h := Nat.totient_dvd_of_dvd h18
      have he : Nat.totient 18 = 6 := by decide
      rw [he] at h
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h
    have hpow : (3:ℕ)^6 ≤ 3^d.totient := Nat.pow_le_pow_right (by decide) hphi
    norm_num at hpow hlow
    omega

/-- Unconditional specialization of the new primitive packing theorem. -/
theorem divisor_count_primitive_unconditional {n : ℕ} (hn : 1 < n)
    (hpow : (2^n-1).Powerful) :
    n.divisors.card - 1 - (if 6 ∣ n then 1 else 0) ≤
      n.primeFactors.card - 1 + (externalW n).card :=
  divisor_count_primitive hn hpow base_two_primitive

/-- Every nonunit divisor except six above the support forces a
distinct-order external Wieferich witness larger than that divisor. -/
theorem high_divisor_external_unconditional {n d P : ℕ} (hn : n ≠ 0)
    (hd : 1 < d) (hd6 : d ≠ 6) (hdn : d ∣ n) (hpow : (2^n-1).Powerful)
    (hbound : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ P) (hlarge : P ≤ d) :
    ∃ q : ℕ, q.Prime ∧ d < q ∧ ¬ q ∣ n ∧
      orderOf (2:ZMod q) = d ∧ q^2 ∣ C d ∧ q^2 ∣ 2^(q-1)-1 :=
  high_primitive_external hn hd hdn hpow hbound hlarge (base_two_primitive d hd hd6)

/-- The whole exceptional exponent, not merely its largest prime-power
divisor, is the exact order of a larger Wieferich prime. -/
theorem exceptional_full_order {n : ℕ} (hn : 1 < n)
    (hpow : (2^n-1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ ¬ q ∣ n ∧
      orderOf (2:ZMod q) = n ∧ q^2 ∣ C n ∧ q^2 ∣ 2^(q-1)-1 := by
  have hn0 : n ≠ 0 := by omega
  have hn6 : n ≠ 6 := by
    intro h
    subst n
    have hm : 7 ∈ (2^(6:ℕ)-1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
    exact (by decide : ¬ (7:ℕ)^2 ∣ 2^(6:ℕ)-1) (hpow 7 hm)
  exact high_divisor_external_unconditional hn0 hn hn6 dvd_rfl hpow
    (fun q _ hqd => Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqd) le_rfl

/-- Every finite set of nontrivial exceptional exponents has at least
as many distinct full-order Wieferich witnesses. -/
theorem exceptional_order_injection (S : Finset ℕ)
    (hs : ∀ n ∈ S, 1 < n ∧ (2^n-1).Powerful) :
    ∃ W : Finset ℕ, W.card = S.card ∧
      ∀ q ∈ W, q.Prime ∧ q^2 ∣ 2^(q-1)-1 ∧ orderOf (2:ZMod q) ∈ S := by
  classical
  have H (n : ℕ) (hn : n ∈ S) :
      ∃ q : ℕ, q.Prime ∧ n < q ∧ ¬ q ∣ n ∧
        orderOf (2:ZMod q) = n ∧ q^2 ∣ C n ∧ q^2 ∣ 2^(q-1)-1 :=
    exceptional_full_order (hs n hn).1 (hs n hn).2
  let f : ℕ → ℕ := fun n => if hn : n ∈ S then Classical.choose (H n hn) else 0
  have hf (n : ℕ) (hn : n ∈ S) :
      (f n).Prime ∧ n < f n ∧ ¬ f n ∣ n ∧
        orderOf (2:ZMod (f n)) = n ∧ (f n)^2 ∣ C n ∧ (f n)^2 ∣ 2^(f n-1)-1 := by
    have he : f n = Classical.choose (H n hn) := by simp only [f,dite_eq_left hn]
    -- Bundle the dependent order expression as a function of the modulus.
    let ord (q : ℕ) : ℕ := orderOf (2:ZMod q)
    change (f n).Prime ∧ n < f n ∧ ¬ f n ∣ n ∧
      ord (f n) = n ∧ (f n)^2 ∣ C n ∧ (f n)^2 ∣ 2^(f n-1)-1
    rw [he]
    exact Classical.choose_spec (H n hn)
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    have hA := (hf a ha).2.2.2.1
    have hB := (hf b hb).2.2.2.1
    rw [← he] at hB
    exact hA.symm.trans hB
  refine ⟨S.image f, card_image_of_injOn hinj, ?_⟩
  intro q hq
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hq
  have h := hf n hn
  exact ⟨h.1,h.2.2.2.2.2, h.2.2.2.1.symm ▸ hn⟩

/-- Failure of eventual non-powerfulness forces unbounded ordinary
Wieferich primes at full exceptional orders, not just partial orders. -/
theorem unbounded_full_order_of_not_eventual
    (h : ¬ Erdos936.EventuallyNotPowerful (2 ^ · - 1)) :
    ∀ B : ℕ, ∃ n q : ℕ, B < n ∧ n < q ∧ q.Prime ∧
      (2^n-1).Powerful ∧ orderOf (2:ZMod q) = n ∧ q^2 ∣ 2^(q-1)-1 := by
  intro B
  have hex : ∃ n : ℕ, max B 1 < n ∧ (2^n-1).Powerful := by
    by_contra! hbad
    apply h
    rw [Erdos936.EventuallyNotPowerful,Filter.eventually_atTop]
    exact ⟨max B 1+1,fun n hn => hbad n (by omega)⟩
  obtain ⟨n,hn,hpow⟩ := hex
  obtain ⟨q,hq,hgt,_,ho,_,hW⟩ := exceptional_full_order (by omega : 1<n) hpow
  exact ⟨n,q,by omega,hgt,hq,hpow,ho,hW⟩

#print axioms norm_lower_nonprimepower
#print axioms base_two_primitive
#print axioms divisor_count_primitive_unconditional
#print axioms high_divisor_external_unconditional
#print axioms exceptional_full_order
#print axioms exceptional_order_injection
#print axioms unbounded_full_order_of_not_eventual
end Erdos936.PrimitiveGap
