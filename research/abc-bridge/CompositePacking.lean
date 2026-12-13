import CubicPacking
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Squarefree

namespace Erdos936.CompositePacking
open Finset Polynomial
open scoped BigOperators

/-- Positive integral value of the cyclotomic polynomial at 2. -/
noncomputable def C (d : ℕ) : ℕ := (eval (2:ℤ) (cyclotomic d ℤ)).natAbs

theorem cast_C (d : ℕ) : (C d : ℤ) = eval 2 (cyclotomic d ℤ) := by
  exact Int.natAbs_of_nonneg (cyclotomic_pos' d (by decide : (1:ℤ)<2)).le

theorem C_pos (d : ℕ) : 0 < C d := by
  have h := cyclotomic_pos' d (by decide : (1:ℤ)<2)
  rw [← cast_C] at h
  exact_mod_cast h

theorem eval_cast_C (d q : ℕ) :
    (C d : ZMod q) = eval 2 (cyclotomic d (ZMod q)) := by
  have h := congrArg (Int.castRingHom (ZMod q)) (cast_C d)
  rw [← eval_map_apply, map_cyclotomic] at h
  simpa using h

theorem C_prod {n : ℕ} (hn : n ≠ 0) :
    (∏ d ∈ n.divisors, C d) = 2^n-1 := by
  have h := congrArg (eval (2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero hn) ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,← cast_C] at h
  have hp : 1 ≤ (2:ℕ)^n := Nat.one_le_two_pow
  exact_mod_cast h

/-- Every squarefree index greater than one gives a value congruent to
3 modulo 4, including indices with arbitrarily many prime factors. -/
theorem squarefree_eval_mod_four (d : ℕ) (hd : 1 < d) (hs : Squarefree d) :
    eval (2 : ZMod 4) (cyclotomic d (ZMod 4)) = 3 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hd)
    obtain ⟨m,hm⟩ := hpd
    have hs' : Squarefree (p*m) := hm ▸ hs
    obtain ⟨hcop,_,hsm⟩ := Nat.squarefree_mul_iff.mp hs'
    have hn : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop
    have hp2 := hp.two_le
    have hm0 : m ≠ 0 := by intro h; rw [h,mul_zero] at hm; omega
    have hml : m < d := by
      rw [hm]
      nlinarith
    have hpow : (2:ZMod 4)^p = 0 := by
      obtain ⟨k,hk⟩ : ∃ k : ℕ, p = 2+k := ⟨p-2,by omega⟩
      rw [hk,pow_add]
      have h : (2:ZMod 4)^2=0 := by decide
      rw [h,zero_mul]
    have hE := congrArg (eval (2:ZMod 4))
      (cyclotomic_expand_eq_cyclotomic_mul hp hn (ZMod 4))
    rw [expand_eval,hpow,eval_mul,mul_comm m p,← hm] at hE
    by_cases h1 : m=1
    · subst m
      have hzero : eval (0:ZMod 4) (cyclotomic 1 (ZMod 4)) = 3 := by
        simp [cyclotomic_one]; decide
      have hone : eval (2:ZMod 4) (cyclotomic 1 (ZMod 4)) = 1 := by
        simp [cyclotomic_one]; decide
      rw [hzero,hone,mul_one] at hE
      exact hE.symm
    · have hm1 : 1 < m := by omega
      have hzero : eval (0:ZMod 4) (cyclotomic m (ZMod 4)) = 1 := by
        rw [← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ hm1]
      rw [hzero,ih m hml hm1 hsm] at hE
      have h := congrArg (fun z : ZMod 4 => z*3) hE
      have h33 : (3:ZMod 4)*3=1 := by decide
      rw [one_mul,mul_assoc,h33,mul_one] at h
      exact h.symm

theorem squarefree_C_mod_four {d : ℕ} (hd : 1 < d) (hs : Squarefree d) :
    C d % 4 = 3 := by
  have h := eval_cast_C d 4
  rw [squarefree_eval_mod_four d hd hs] at h
  exact (ZMod.natCast_eq_natCast_iff' (C d) 3 4).mp (by simpa using h)

theorem squarefree_C_nonsquare {d : ℕ} (hd : 1 < d) (hs : Squarefree d) :
    Erdos936.CyclotomicCubic.Nonsquare (C d) := by
  rintro ⟨y,hy⟩
  have h := squarefree_C_mod_four hd hs
  rw [hy,Nat.pow_mod] at h
  have hy4 : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  rcases hy4 with e|e|e|e <;> rw [e] at h <;> norm_num at h

/-- At indices coprime to q, a prime factor determines the exact order. -/
theorem primitive_order {q d : ℕ} (hq : q.Prime) (hqd : ¬ q ∣ d)
    (h : q ∣ C d) : orderOf (2 : ZMod q) = d := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero (d : ZMod q) := ⟨fun hz => hqd ((ZMod.natCast_eq_zero_iff d q).mp hz)⟩
  have hz : (C d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (C d) q).mpr h
  rw [eval_cast_C] at hz
  have hr : IsRoot (cyclotomic d (ZMod q)) (2 : ZMod q) := hz
  exact (isRoot_cyclotomic_iff.mp hr).eq_orderOf.symm

/-- Squarefree indices divisible by the characteristic have only the
one additional slot d=q*ord_q(2). -/
theorem imprimitive_squarefree_order {q d : ℕ} (hq : q.Prime) (hs : Squarefree d)
    (hqd : q ∣ d) (h : q ∣ C d) : d = q * orderOf (2 : ZMod q) := by
  obtain ⟨m,hm⟩ := hqd
  have hs' : Squarefree (q*m) := hm ▸ hs
  have hcop := (Nat.squarefree_mul_iff.mp hs').1
  have hn := hq.coprime_iff_not_dvd.mp hcop
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero (m : ZMod q) := ⟨fun hz => hn ((ZMod.natCast_eq_zero_iff m q).mp hz)⟩
  have hz : (C d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (C d) q).mpr h
  rw [eval_cast_C,hm] at hz
  have hr : IsRoot (cyclotomic (q^1*m) (ZMod q)) (2:ZMod q) := by
    simpa using hz
  have hroot := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hr)
  rw [hm,hroot.eq_orderOf]

/-- Exactly two possible squarefree indices per internal prime, and
one per external prime. This is a hard capacity bound, not a heuristic. -/
theorem squarefree_slot_unique {q a b : ℕ} (hq : q.Prime)
    (ha : Squarefree a) (hb : Squarefree b) (hqa : q ∣ C a) (hqb : q ∣ C b)
    (hslot : (q ∣ a) ↔ (q ∣ b)) : a=b := by
  by_cases h : q ∣ a
  · rw [imprimitive_squarefree_order hq ha h hqa,
      imprimitive_squarefree_order hq hb (hslot.mp h) hqb]
  · exact (primitive_order hq h hqa).symm.trans
      (primitive_order hq (fun hb => h (hslot.mpr hb)) hqb)

/-- For a prime outside the exponent support, only one cyclotomic
factor can contain it, and the full square divisibility transports. -/
theorem external_square {n d q : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hq : q.Prime) (hqn : ¬ q ∣ n) (hqd : q ∣ C d)
    (hpow : (2^n-1).Powerful) : q^2 ∣ C d := by
  classical
  have hdm : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd,hn⟩
  have hM : q ∣ 2^n-1 := by
    rw [← C_prod hn]
    exact hqd.trans (dvd_prod_of_mem C hdm)
  have hM0 : (2^n-1 : ℕ) ≠ 0 := by
    have h := Nat.lt_two_pow_self (n:=n)
    omega
  have hs := hpow q (Nat.mem_primeFactors.mpr ⟨hq,hM,hM0⟩)
  rw [← C_prod hn,← Finset.mul_prod_erase _ _ hdm] at hs
  have avoid (S : Finset ℕ) (hS : ∀ e ∈ S, ¬ q ∣ C e) :
      ¬ q ∣ ∏ e ∈ S, C e := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact fun h => hq.ne_one (Nat.dvd_one.mp h)
    | @insert e S he ih =>
      rw [prod_insert he]
      exact hq.not_dvd_mul (hS e (mem_insert_self _ _))
        (ih (fun x hx => hS x (mem_insert_of_mem hx)))
  have hno : ¬ q ∣ ∏ e ∈ n.divisors.erase d, C e := by
    apply avoid
    intro e he hqe
    have hne := (mem_erase.mp he).1
    have hed := (Nat.mem_divisors.mp (mem_erase.mp he).2).1
    have heq := (primitive_order hq (fun h => hqn (h.trans hed)) hqe).symm.trans
      (primitive_order hq (fun h => hqn (h.trans hd)) hqd)
    exact hne heq
  exact ((hq.coprime_iff_not_dvd.mpr hno).pow_left 2).dvd_of_dvd_mul_right hs

/-- Each squarefree layer either pays an internal slot or a new cube. -/
theorem squarefree_internal_or_cube {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hd1 : 1 < d) (hs : Squarefree d) (hpow : (2^n-1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ q ∣ C d ∧ (q ∣ n ∨ q^3 ∣ C d) := by
  classical
  by_cases hi : ∃ q : ℕ, q.Prime ∧ q ∣ C d ∧ q ∣ n
  · obtain ⟨q,hq,hqc,hqn⟩ := hi
    exact ⟨q,hq,hqc,Or.inl hqn⟩
  · have hP : (C d).Powerful := by
      intro q hq
      obtain ⟨hp,hqc,_⟩ := Nat.mem_primeFactors.mp hq
      exact external_square hn hd hp (fun h => hi ⟨q,hp,hqc,h⟩) hqc hpow
    obtain ⟨q,hq,hcube⟩ := Erdos936.CyclotomicCubic.powerful_nonsquare_cube
      (C_pos d).ne' hP (squarefree_C_nonsquare hd1 hs)
    exact ⟨q,hq,(dvd_pow_self _ (by decide : 3 ≠ 0)).trans hcube,Or.inr hcube⟩

#print axioms C_prod
#print axioms squarefree_C_mod_four
#print axioms squarefree_C_nonsquare
#print axioms primitive_order
#print axioms imprimitive_squarefree_order
#print axioms squarefree_slot_unique
#print axioms external_square
#print axioms squarefree_internal_or_cube
end Erdos936.CompositePacking
