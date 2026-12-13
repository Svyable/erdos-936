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

/-- A nonsquare layer either pays an internal slot or a new cube. -/
theorem nonsquare_internal_or_cube {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hs : Erdos936.CyclotomicCubic.Nonsquare (C d)) (hpow : (2^n-1).Powerful) :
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
      (C_pos d).ne' hP hs
    exact ⟨q,hq,(dvd_pow_self _ (by decide : 3 ≠ 0)).trans hcube,Or.inr hcube⟩

/-- Each squarefree layer either pays an internal slot or a new cube. -/
theorem squarefree_internal_or_cube {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hd1 : 1 < d) (hs : Squarefree d) (hpow : (2^n-1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ q ∣ C d ∧ (q ∣ n ∨ q^3 ∣ C d) :=
  nonsquare_internal_or_cube hn hd (squarefree_C_nonsquare hd1 hs) hpow

/-- Mathlib cyclotomic evaluation agrees with the certified
prime-power layer definition. -/
theorem C_prime_power {p k : ℕ} (hp : p.Prime) :
    C (p^(k+1)) = Erdos936.CyclotomicCubic.layer p k := by
  apply Int.ofNat.inj
  change (C (p^(k+1)) : ℤ) = (Erdos936.CyclotomicCubic.layer p k : ℤ)
  rw [cast_C,cyclotomic_prime_pow_eq_geom_sum hp]
  simp [Erdos936.CyclotomicCubic.layer,eval_finsetSum]

/-- The combined family: every squarefree divisor above one, and every
positive prime-power divisor. -/
def GoodIndex (d : ℕ) : Prop :=
  (1 < d ∧ Squarefree d) ∨ ∃ p k : ℕ, p.Prime ∧ d = p^(k+1)

theorem good_nonsquare {d : ℕ} (hd : GoodIndex d) :
    Erdos936.CyclotomicCubic.Nonsquare (C d) := by
  rcases hd with ⟨h1,hs⟩ | ⟨p,k,hp,rfl⟩
  · exact squarefree_C_nonsquare h1 hs
  · rw [C_prime_power hp]
    exact Erdos936.CyclotomicCubic.all_layer_nonsquare hp k

/-- If an internal prime divides the index, that index must be squarefree
in the combined family. At prime-power indices the prime is external
to the index itself. -/
theorem good_imprimitive_squarefree {q d : ℕ} (hq : q.Prime)
    (hd : GoodIndex d) (hqd : q ∣ d) (hqc : q ∣ C d) : Squarefree d := by
  rcases hd with ⟨_,hs⟩ | ⟨p,k,hp,rfl⟩
  · exact hs
  · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
    rw [C_prime_power hp] at hqc
    have hgt := Erdos936.CyclotomicCubic.layer_prime_gt_order hp hq hqc
    have hle : p ≤ p^(k+1) :=
      Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
    omega

theorem good_slot_unique {q a b : ℕ} (hq : q.Prime)
    (ha : GoodIndex a) (hb : GoodIndex b) (hqa : q ∣ C a) (hqb : q ∣ C b)
    (hslot : (q ∣ a) ↔ (q ∣ b)) : a=b := by
  by_cases h : q ∣ a
  · rw [imprimitive_squarefree_order hq (good_imprimitive_squarefree hq ha h hqa) h hqa,
      imprimitive_squarefree_order hq
        (good_imprimitive_squarefree hq hb (hslot.mp h) hqb) (hslot.mp h) hqb]
  · exact (primitive_order hq h hqa).symm.trans
      (primitive_order hq (fun hb => h (hslot.mpr hb)) hqb)

theorem good_gt_one {d : ℕ} (hd : GoodIndex d) : 1 < d := by
  rcases hd with ⟨h,_⟩ | ⟨p,k,hp,rfl⟩
  · exact h
  · have hle : p ≤ p^(k+1) :=
      Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
    exact hp.one_lt.trans_le hle

private theorem prime_ne_two_of_C {q d : ℕ} (hd : 1 < d) (hqc : q ∣ C d) :
    q ≠ 2 := by
  intro h
  subst q
  have hz := (ZMod.natCast_eq_zero_iff (C d) 2).mpr hqc
  rw [eval_cast_C] at hz
  have h2 : (2:ZMod 2) = 0 := by decide
  rw [h2,← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ hd] at hz
  exact one_ne_zero hz

private theorem order_dvd_pred {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    orderOf (2:ZMod q) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (2:ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

/-- Any internal prime which pays for a layer must have a smaller
prime also in the exponent support. Thus the least prime pays neither
its primitive nor its imprimitive slot. -/
theorem internal_requires_smaller {n d q : ℕ} (hd : GoodIndex d) (hdn : d ∣ n)
    (hq : q.Prime) (hqc : q ∣ C d) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r < q := by
  have hq2 := prime_ne_two_of_C (good_gt_one hd) hqc
  have ho := order_dvd_pred hq hq2
  have hpos : 0 < orderOf (2:ZMod q) := Nat.pos_of_dvd_of_pos ho (by have := hq.two_le; omega)
  have hne : orderOf (2:ZMod q) ≠ 1 := by
    intro h
    have h2 := orderOf_eq_one_iff.mp h
    have hmod : 1 ≡ 2 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff 1 2 q).mp (by simpa using h2.symm)
    have hdiv : q ∣ 1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hmod
    exact hq.ne_one (Nat.dvd_one.mp hdiv)
  have hod : orderOf (2:ZMod q) ∣ d := by
    by_cases hqd : q ∣ d
    · rw [imprimitive_squarefree_order hq (good_imprimitive_squarefree hq hd hqd hqc) hqd hqc]
      exact dvd_mul_left _ _
    · rw [primitive_order hq hqd hqc]
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hne
  have hlt : r < q := by
    have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) (hrd.trans ho)
    have hh := hq.two_le
    omega
  exact ⟨r,hr,hrd.trans (hod.trans hdn),hlt⟩

/-- An external cube charged to a good index has exact order d and
is genuinely a cubic Wieferich prime. -/
theorem external_cube_wieferich {n d q : ℕ} (hd : GoodIndex d) (hdn : d ∣ n)
    (hq : q.Prime) (hqn : ¬ q ∣ n) (hc : q^3 ∣ C d) :
    orderOf (2:ZMod q) = d ∧ q^3 ∣ 2^(q-1)-1 := by
  have hqc : q ∣ C d := (dvd_pow_self q (by decide : 3 ≠ 0)).trans hc
  have ho := primitive_order hq (fun h => hqn (h.trans hdn)) hqc
  have hdq : d ∣ q-1 := ho ▸ order_dvd_pred hq (prime_ne_two_of_C (good_gt_one hd) hqc)
  have hD : d ≠ 0 := by have := good_gt_one hd; omega
  have hC : C d ∣ 2^d-1 := by
    rw [← C_prod hD]
    exact dvd_prod_of_mem C (Nat.mem_divisors.mpr ⟨dvd_rfl,hD⟩)
  exact ⟨ho,hc.trans (hC.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdq))⟩

/-- All external cubes, with no restriction on their order. -/
noncomputable def externalAll (n : ℕ) : Finset ℕ := by
  classical
  exact (2^n-1).primeFactors.filter (fun q => ¬ q ∣ n ∧ q^3 ∣ 2^n-1)

/-- The actual reservoir needed by the packing theorem. An external
cube must occur in a good-order layer of the same exponent. -/
noncomputable def externalGood (n : ℕ) : Finset ℕ := by
  classical
  exact (externalAll n).filter
    (fun q => ∃ d : ℕ, GoodIndex d ∧ d ∣ n ∧ q^3 ∣ C d)

theorem externalGood_wieferich {n q : ℕ} (hq : q ∈ externalGood n) :
    q.Prime ∧ q^3 ∣ 2^(q-1)-1 ∧
      GoodIndex (orderOf (2:ZMod q)) ∧ orderOf (2:ZMod q) ∣ n := by
  classical
  unfold externalGood at hq
  obtain ⟨ha,d,hd,hdn,hcube⟩ := mem_filter.mp hq
  unfold externalAll at ha
  obtain ⟨hm,hnot,_⟩ := mem_filter.mp ha
  have hp := Nat.prime_of_mem_primeFactors hm
  obtain ⟨ho,hW⟩ := external_cube_wieferich hd hdn hp hnot hcube
  exact ⟨hp,hW,ho.symm ▸ hd,ho.symm ▸ hdn⟩

/-- Internal prime q can only pay for an index at most q*(q-1).
Primitive and imprimitive cases are both included. -/
theorem internal_index_capacity {d q : ℕ} (hd : GoodIndex d)
    (hq : q.Prime) (hqc : q ∣ C d) : d ≤ q*(q-1) := by
  have hq2 := prime_ne_two_of_C (good_gt_one hd) hqc
  have hpos : 0 < q-1 := by have := hq.two_le; omega
  have hle : orderOf (2:ZMod q) ≤ q-1 :=
    Nat.le_of_dvd hpos (order_dvd_pred hq hq2)
  by_cases hqd : q ∣ d
  · rw [imprimitive_squarefree_order hq (good_imprimitive_squarefree hq hd hqd hqc) hqd hqc]
    exact Nat.mul_le_mul_left _ hle
  · rw [← primitive_order hq hqd hqc]
    exact hle.trans (by have := hq.two_le; nlinarith)

/-- Every good index above the square of the prime support bound
forces an external cubic Wieferich prime larger than the full index. -/
theorem large_index_forces_large_cube {n d P : ℕ} (hn : n ≠ 0)
    (hpow : (2^n-1).Powerful) (hd : GoodIndex d) (hdn : d ∣ n)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ P)
    (hlarge : P*(P-1) < d) :
    ∃ q : ℕ, q.Prime ∧ d < q ∧ ¬ q ∣ n ∧
      q^3 ∣ C d ∧ q^3 ∣ 2^(q-1)-1 := by
  obtain ⟨q,hq,hC,hcase⟩ := nonsquare_internal_or_cube hn hdn (good_nonsquare hd) hpow
  have hnot : ¬ q ∣ n := by
    intro hqn
    have hle := hmax q hq hqn
    have hcap := internal_index_capacity hd hq hC
    have hmul : q*(q-1) ≤ P*(P-1) :=
      Nat.mul_le_mul hle (Nat.sub_le_sub_right hle _)
    exact (not_lt_of_ge (hcap.trans hmul)) hlarge
  have hc := hcase.resolve_left hnot
  obtain ⟨ho,hW⟩ := external_cube_wieferich hd hdn hq hnot hc
  have hpos : 0 < q-1 := by have := hq.two_le; omega
  have hD : d ≤ q-1 := Nat.le_of_dvd hpos
    (ho ▸ order_dvd_pred hq (prime_ne_two_of_C (good_gt_one hd) hC))
  exact ⟨q,hq,lt_of_le_of_lt hD (by have := hq.two_le; omega),hnot,hc,hW⟩

/-- Any finite family of nonsquare squarefree layers consumes distinct
slots. Internal primes have two slots, external cubic primes only one. -/
theorem combined_packing {n : ℕ} (hn1 : 1 < n)
    (hpow : (2^n-1).Powerful) (S : Finset ℕ)
    (hS : ∀ d ∈ S, GoodIndex d ∧ d ∣ n) :
    S.card ≤ 2*(n.primeFactors.card-1) + (externalGood n).card := by
  classical
  have hn : n ≠ 0 := by omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn1)
  have hne : n.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,hn⟩⟩
  let a := n.primeFactors.min' hne
  have ha : a ∈ n.primeFactors := min'_mem _ _
  have H (d : ℕ) (hd : d ∈ S) :
      ∃ q : ℕ, q.Prime ∧ q ∣ C d ∧ (q ∣ n ∨ q^3 ∣ C d) :=
    nonsquare_internal_or_cube hn (hS d hd).2 (good_nonsquare (hS d hd).1) hpow
  let f : ℕ → ℕ := fun d => if hd : d ∈ S then Classical.choose (H d hd) else 0
  have hf (d : ℕ) (hd : d ∈ S) :
      (f d).Prime ∧ f d ∣ C d ∧ (f d ∣ n ∨ (f d)^3 ∣ C d) := by
    simp only [f,dite_eq_left hd]
    exact Classical.choose_spec (H d hd)
  let slot : ℕ → ℕ × Bool := fun d => (f d,decide (f d ∣ d))
  have hinj : Set.InjOn slot (↑S : Set ℕ) := by
    intro a ha b hb he
    have hq : f a = f b := congrArg Prod.fst he
    have hB := hf b hb
    rw [← hq] at hB
    have hbool : decide (f a ∣ a) = decide (f b ∣ b) := congrArg Prod.snd he
    rw [← hq] at hbool
    have hslot : (f a ∣ a) ↔ (f a ∣ b) := by
      by_cases h1 : f a ∣ a <;> by_cases h2 : f a ∣ b <;> simp_all
    exact good_slot_unique (hf a ha).1 (hS a ha).1 (hS b hb).1
      (hf a ha).2.1 hB.2.1 hslot
  let I := (n.primeFactors.erase a).product (univ : Finset Bool)
  let E := (externalGood n).image (fun q => (q,false))
  have hsub : S.image slot ⊆ I ∪ E := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hC,hcase⟩ := hf d hd
    have hdn := (hS d hd).2
    by_cases hqn : f d ∣ n
    · apply mem_union_left
      obtain ⟨r,hr,hrd,hrlt⟩ := internal_requires_smaller (hS d hd).1 hdn hp hC
      have hmin : a ≤ r := min'_le _ _ (Nat.mem_primeFactors.mpr ⟨hr,hrd,hn⟩)
      exact mem_product.mpr ⟨mem_erase.mpr
        ⟨ne_of_gt (hmin.trans_lt hrlt),Nat.mem_primeFactors.mpr ⟨hp,hqn,hn⟩⟩,mem_univ _⟩
    · have hc := hcase.resolve_left hqn
      have hdm := Nat.mem_divisors.mpr ⟨hdn,hn⟩
      have hM : (f d)^3 ∣ 2^n-1 := by
        rw [← C_prod hn]
        exact hc.trans (dvd_prod_of_mem C hdm)
      have hM0 : (2^n-1 : ℕ) ≠ 0 := by
        have h := Nat.lt_two_pow_self (n:=n)
        omega
      have hm : f d ∈ externalAll n := by
        unfold externalAll
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hp,(dvd_pow_self _ (by decide : 3 ≠ 0)).trans hM,hM0⟩,hqn,hM⟩
      have hnot : ¬ f d ∣ d := fun h => hqn (h.trans hdn)
      apply mem_union_right
      apply mem_image.mpr
      have hgood : f d ∈ externalGood n := by
        unfold externalGood
        exact mem_filter.mpr ⟨hm,d,(hS d hd).1,hdn,hc⟩
      exact ⟨f d,hgood,by simp [slot,hnot]⟩
  have hI : I.card = 2*(n.primeFactors.card-1) := by
    simp [I,Finset.card_product,card_erase_of_mem ha,mul_comm]
  have hE : E.card ≤ (externalGood n).card := card_image_le
  have h := (card_le_card hsub).trans (card_union_le I E)
  rw [card_image_of_injOn hinj,hI] at h
  omega

theorem squarefree_packing {n : ℕ} (hn : 1 < n)
    (hpow : (2^n-1).Powerful) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 < d ∧ Squarefree d ∧ d ∣ n) :
    S.card ≤ 2*(n.primeFactors.card-1) + (externalGood n).card :=
  combined_packing hn hpow S (fun d hd => ⟨Or.inl ⟨(hS d hd).1,(hS d hd).2.1⟩,(hS d hd).2.2⟩)

private theorem prod_primes_ne_zero (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : (∏ p ∈ s,p) ≠ 0 :=
  (Finset.prod_pos (fun p hp => (hs p hp).pos)).ne'

private theorem squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime) :
    Squarefree (∏ p ∈ s,p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hP := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s,q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hpf : (∏ q ∈ s,q).primeFactors = s := Nat.primeFactors_prod hs'
    have hnot : ¬ p ∣ ∏ q ∈ s,q := by
      intro h
      apply hp
      rw [← hpf]
      exact Nat.mem_primeFactors.mpr ⟨hP,h,prod_primes_ne_zero s hs'⟩
    rw [prod_insert hp]
    exact (Nat.squarefree_mul (hP.coprime_iff_not_dvd.mpr hnot)).mpr
      ⟨hP.squarefree,ih hs'⟩

private theorem radical_dvd {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors,p) ∣ n := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact dvd_pow_self p ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    hn (Nat.dvd_of_mem_primeFactors hp)).ne'

/-- Exponential-in-support lower bound, with no assumption about the
number or distribution of cubic Wieferich primes. -/
theorem combined_support_bound {n : ℕ} (hn : 1 < n) (hpow : (2^n-1).Powerful) :
    (2^n.primeFactors.card - 1) +
      (∑ p ∈ n.primeFactors, (n.factorization p - 1)) ≤
      2*(n.primeFactors.card-1) + (externalGood n).card := by
  classical
  have hn0 : n ≠ 0 := by omega
  let P := n.primeFactors.powerset.erase ∅
  let g : Finset ℕ → ℕ := fun s => ∏ p ∈ s,p
  have hp (s : Finset ℕ) (hs : s ∈ P) : ∀ p ∈ s,p.Prime := by
    intro p hm
    exact Nat.prime_of_mem_primeFactors
      ((mem_powerset.mp (mem_erase.mp hs).2) hm)
  have hi : Set.InjOn g (↑P : Set (Finset ℕ)) := by
    intro a ha b hb he
    have h1 : (g a).primeFactors = a := Nat.primeFactors_prod (hp a ha)
    have h2 : (g b).primeFactors = b := Nat.primeFactors_prod (hp b hb)
    rw [he] at h1
    exact h1.symm.trans h2
  have hcard : (P.image g).card = 2^n.primeFactors.card-1 := by
    rw [card_image_of_injOn hi]
    simp [P,card_erase_of_mem (show (∅:Finset ℕ) ∈ n.primeFactors.powerset by simp),
      card_powerset]
  have hS : ∀ d ∈ P.image g, 1 < d ∧ Squarefree d ∧ d ∣ n := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    have hsub := mem_powerset.mp (mem_erase.mp hs).2
    have hne : s.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
    obtain ⟨p,hps⟩ := hne
    have hle : p ≤ g s := Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_primes_ne_zero s (hp s hs)))
      (dvd_prod_of_mem id hps)
    exact ⟨(hp s hs p hps).one_lt.trans_le hle,squarefree_prod_primes s (hp s hs),
      (prod_dvd_prod_of_subset _ _ _ hsub).trans (radical_dvd hn0)⟩
  let L := n.primeFactors.sigma (fun p => (range (n.factorization p)).erase 0)
  let F : Erdos936.CubicPacking.LayerIndex → ℕ := Erdos936.CubicPacking.indexOrder
  have hL (a : Erdos936.CubicPacking.LayerIndex) (ha : a ∈ L) :
      a.1.Prime ∧ 0 < a.2 ∧ F a ∣ n := by
    obtain ⟨hm,hk⟩ := mem_sigma.mp ha
    have hP := Nat.prime_of_mem_primeFactors hm
    exact ⟨hP, Nat.pos_of_ne_zero (mem_erase.mp hk).1,
      (hP.pow_dvd_iff_le_factorization hn0).mpr (mem_range.mp (mem_erase.mp hk).2)⟩
  have hinj : Set.InjOn F (↑L : Set Erdos936.CubicPacking.LayerIndex) := by
    intro a ha b hb he
    have hpa := (hL a ha).1
    have hpb := (hL b hb).1
    cases a with
    | mk p k =>
      cases b with
      | mk r j =>
        change p.Prime at hpa
        change r.Prime at hpb
        change p^(k+1) = r^(j+1) at he
        have hpdiv : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
        rw [he] at hpdiv
        have hpr := (Nat.prime_dvd_prime_iff_eq hpa hpb).mp (hpa.dvd_of_dvd_pow hpdiv)
        subst r
        have hkj : k=j := by
          rcases lt_trichotomy k j with h|h|h
          · exact False.elim ((Nat.pow_lt_pow_right hpa.one_lt (show k+1 < j+1 by omega)).ne he)
          · exact h
          · exact False.elim ((Nat.pow_lt_pow_right hpa.one_lt (show j+1 < k+1 by omega)).ne he.symm)
        subst j
        rfl
  have hLcard : (L.image F).card = ∑ p ∈ n.primeFactors, (n.factorization p - 1) := by
    rw [card_image_of_injOn hinj]
    unfold L
    rw [card_sigma]
    apply sum_congr rfl
    intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
    rw [card_erase_of_mem (mem_range.mpr hpos),card_range]
  have hdis : Disjoint (P.image g) (L.image F) := by
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have hs := (hS (F a) hd).2.1
    have ha' := hL a ha
    have hdiv : a.1^2 ∣ F a := by
      unfold F Erdos936.CubicPacking.indexOrder
      exact pow_dvd_pow _ (by omega)
    exact (Nat.squarefree_iff_prime_squarefree.mp hs a.1 ha'.1)
      (by simpa [pow_two] using hdiv)
  have hgood : ∀ d ∈ P.image g ∪ L.image F, GoodIndex d ∧ d ∣ n := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · exact ⟨Or.inl ⟨(hS d h).1,(hS d h).2.1⟩,(hS d h).2.2⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨Or.inr ⟨a.1,a.2,(hL a ha).1,rfl⟩,(hL a ha).2.2⟩
  have h := combined_packing hn hpow _ hgood
  rw [card_union_eq_card_add_card.mpr hdis,hcard,hLcard] at h
  exact h

theorem exponential_support_bound {n : ℕ} (hn : 1 < n) (hpow : (2^n-1).Powerful) :
    2^n.primeFactors.card - 1 ≤
      2*(n.primeFactors.card-1) + (externalGood n).card := by
  have h := combined_support_bound hn hpow
  omega

#print axioms C_prod
#print axioms squarefree_C_mod_four
#print axioms squarefree_C_nonsquare
#print axioms primitive_order
#print axioms imprimitive_squarefree_order
#print axioms squarefree_slot_unique
#print axioms external_square
#print axioms nonsquare_internal_or_cube
#print axioms squarefree_internal_or_cube
#print axioms C_prime_power
#print axioms good_nonsquare
#print axioms good_imprimitive_squarefree
#print axioms good_slot_unique
#print axioms internal_requires_smaller
#print axioms external_cube_wieferich
#print axioms externalGood_wieferich
#print axioms internal_index_capacity
#print axioms large_index_forces_large_cube
#print axioms combined_packing
#print axioms squarefree_packing
#print axioms combined_support_bound
#print axioms exponential_support_bound
end Erdos936.CompositePacking
