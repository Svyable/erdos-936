import CompositePacking

/-!
# Full divisor packing for powerful Mersenne exponents

Unlike the cubic argument, every nonunit divisor of an exponent contributes
to the demand, whether or not its cyclotomic value is a square. The supply
is ordinary Wieferich primes outside the exponent and exact internal slots.
No conjectural input is used.
-/

namespace Erdos936.FullDivisorPacking
open Erdos936.CompositePacking
open Finset
open Polynomial hiding C
open scoped BigOperators

theorem C_gt_one {d : ℕ} (hd : 1 < d) : 1 < C d := by
  simpa [C] using
    (Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=2) hd (by decide))

private theorem prime_ne_two {q d : ℕ} (hd : 1 < d) (hqc : q ∣ C d) :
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

/-- Every cyclotomic factor has the exact characteristic-stripped order,
including indices with arbitrarily high powers of the characteristic. -/
theorem full_order_factorization {q d : ℕ} (hq : q.Prime) (hd : d ≠ 0)
    (hqc : q ∣ C d) :
    d = q^(d.factorization q) * orderOf (2:ZMod q) := by
  let m := ordCompl[q] d
  have he : q^(d.factorization q)*m = d := Nat.ordProj_mul_ordCompl_eq_self d q
  have hm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hd
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero (m : ZMod q) := ⟨fun hz => hm ((ZMod.natCast_eq_zero_iff m q).mp hz)⟩
  have hz : (C d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (C d) q).mpr hqc
  rw [eval_cast_C,← he] at hz
  have hr : IsRoot (cyclotomic (q^(d.factorization q)*m) (ZMod q)) (2:ZMod q) := hz
  have hp := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hr)
  exact he.symm.trans (congrArg (fun t => q^(d.factorization q)*t) hp.eq_orderOf)

/-- For a fixed prime and a fixed valuation of the index, there is at
most one cyclotomic index that can contain it. -/
theorem full_slot_unique {q a b : ℕ} (hq : q.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hqa : q ∣ C a) (hqb : q ∣ C b)
    (he : a.factorization q = b.factorization q) : a=b := by
  calc
    a = q^(a.factorization q)*orderOf (2:ZMod q) := full_order_factorization hq ha hqa
    _ = q^(b.factorization q)*orderOf (2:ZMod q) := by rw [he]
    _ = b := (full_order_factorization hq hb hqb).symm

theorem order_divides_index {q d : ℕ} (hq : q.Prime) (hd : d ≠ 0)
    (hqc : q ∣ C d) : orderOf (2:ZMod q) ∣ d := by
  rw [full_order_factorization hq hd hqc]
  exact dvd_mul_left _ _

/-- Any prime in a nonunit cyclotomic layer forces a smaller prime
dividing that index. This excludes the smallest prime of n from all
internal slots, not just squarefree ones. -/
theorem requires_smaller_prime {q d : ℕ} (hq : q.Prime) (hd : 1 < d)
    (hqc : q ∣ C d) :
    ∃ r : ℕ, r.Prime ∧ r ∣ d ∧ r < q := by
  have ho := order_dvd_pred hq (prime_ne_two hd hqc)
  have hne : orderOf (2:ZMod q) ≠ 1 := by
    intro h
    have h2 := orderOf_eq_one_iff.mp h
    have hmod : 1 ≡ 2 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff 1 2 q).mp (by simpa using h2.symm)
    have hdiv : q ∣ 1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hmod
    exact hq.ne_one (Nat.dvd_one.mp hdiv)
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hne
  have hle : r ≤ q-1 := Nat.le_of_dvd (by have := hq.two_le; omega)
    (hrd.trans ho)
  exact ⟨r,hr,hrd.trans (order_divides_index hq (by omega) hqc),
    lt_of_le_of_lt hle (by have := hq.two_le; omega)⟩

/-- An external prime in any layer of a powerful Mersenne value is
Wieferich and its multiplicative order is precisely the layer index. -/
theorem external_wieferich {n d q : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hd1 : 1 < d)
    (hq : q.Prime) (hqn : ¬ q ∣ n) (hqc : q ∣ C d)
    (hpow : (2^n-1).Powerful) :
    orderOf (2:ZMod q) = d ∧ q^2 ∣ C d ∧ q^2 ∣ 2^(q-1)-1 := by
  have ho := primitive_order hq (fun h => hqn (h.trans hd)) hqc
  have hs := external_square hn hd hq hqn hqc hpow
  have hdq : d ∣ q-1 := ho ▸ order_dvd_pred hq (prime_ne_two hd1 hqc)
  have hd0 : d ≠ 0 := by omega
  have hC : C d ∣ 2^d-1 := by
    rw [← C_prod hd0]
    exact dvd_prod_of_mem C (Nat.mem_divisors.mpr ⟨dvd_rfl,hd0⟩)
  exact ⟨ho,hs,hs.trans (hC.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdq))⟩

/-- Actual external Wieferich supply, finite and at the same endpoint. -/
noncomputable def externalW (n : ℕ) : Finset ℕ := by
  classical
  exact (2^n-1).primeFactors.filter
    (fun q => ¬ q ∣ n ∧ q^2 ∣ 2^(q-1)-1 ∧ orderOf (2:ZMod q) ∣ n)

/-- The internal prime reservoir only includes primes with nontrivial
order dividing the very same exponent. -/
noncomputable def eligible (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter
    (fun q => 1 < orderOf (2:ZMod q) ∧ orderOf (2:ZMod q) ∣ n)

/-- A full arbitrary subfamily of nonunit divisors consumes at most
one external slot per Wieferich prime and v_q(n)+1 internal slots
per eligible prime. -/
theorem full_packing {n : ℕ} (hn : n ≠ 0) (hpow : (2^n-1).Powerful)
    (S : Finset ℕ) (hS : ∀ d ∈ S, 1 < d ∧ d ∣ n) :
    S.card ≤ (∑ q ∈ eligible n, (n.factorization q+1)) + (externalW n).card := by
  classical
  have H (d : ℕ) (hd : d ∈ S) : ∃ q : ℕ, q.Prime ∧ q ∣ C d :=
    Nat.exists_prime_and_dvd (ne_of_gt (C_gt_one (hS d hd).1))
  let f : ℕ → ℕ := fun d => if hd : d ∈ S then Classical.choose (H d hd) else 0
  have hf (d : ℕ) (hd : d ∈ S) : (f d).Prime ∧ f d ∣ C d := by
    simp only [f,dite_eq_left hd]
    exact Classical.choose_spec (H d hd)
  let slot : ℕ → Sigma (fun _ : ℕ => ℕ) := fun d => ⟨f d,d.factorization (f d)⟩
  have hinj : Set.InjOn slot (↑S : Set ℕ) := by
    intro a ha b hb he
    have hq : f a = f b := congrArg Sigma.fst he
    have hv : a.factorization (f a) = b.factorization (f b) :=
      congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) he
    have hB := (hf b hb).2
    rw [← hq] at hB hv
    exact full_slot_unique (hf a ha).1 (by have := (hS a ha).1; omega)
      (by have := (hS b hb).1; omega) (hf a ha).2 hB hv
  let I := (eligible n).sigma (fun q => range (n.factorization q+1))
  let E := (externalW n).image (fun q => (⟨q,0⟩ : Sigma (fun _ : ℕ => ℕ)))
  have hsub : S.image slot ⊆ I ∪ E := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hC⟩ := hf d hd
    obtain ⟨hd1,hdn⟩ := hS d hd
    have hd0 : d ≠ 0 := by omega
    by_cases hqn : f d ∣ n
    · have hm : f d ∈ eligible n := by
        unfold eligible
        apply mem_filter.mpr
        refine ⟨Nat.mem_primeFactors.mpr ⟨hp,hqn,hn⟩,?_,?_⟩
        · have ho := order_dvd_pred hp (prime_ne_two hd1 hC)
          have hpos : 0 < orderOf (2:ZMod (f d)) :=
            Nat.pos_of_dvd_of_pos ho (by have := hp.two_le; omega)
          have hne : orderOf (2:ZMod (f d)) ≠ 1 := by
            intro h
            have h2 := orderOf_eq_one_iff.mp h
            have hm : 1 ≡ 2 [MOD f d] :=
              (ZMod.natCast_eq_natCast_iff 1 2 (f d)).mp (by simpa using h2.symm)
            exact hp.ne_one (Nat.dvd_one.mp ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hm))
          omega
        · exact (order_divides_index hp hd0 hC).trans hdn
      apply mem_union_left
      apply mem_sigma.mpr
      exact ⟨hm,mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.factorization_le_iff_dvd hd0 hn).mpr hdn (f d)))⟩
    · obtain ⟨ho,hs,hW⟩ := external_wieferich hn hdn hd1 hp hqn hC hpow
      have hM : f d ∣ 2^n-1 := by
        rw [← C_prod hn]
        exact hC.trans (dvd_prod_of_mem C (Nat.mem_divisors.mpr ⟨hdn,hn⟩))
      have hM0 : (2^n-1 : ℕ) ≠ 0 := by
        have h := Nat.lt_two_pow_self (n:=n)
        omega
      have hm : f d ∈ externalW n := by
        unfold externalW
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hM,hM0⟩,hqn,hW,ho.symm ▸ hdn⟩
      have hv : d.factorization (f d) = 0 := by
        by_contra h
        exact hqn ((Nat.dvd_of_factorization_pos h).trans hdn)
      apply mem_union_right
      exact mem_image.mpr ⟨f d,hm,by simp [slot,hv]⟩
  have hI : I.card = ∑ q ∈ eligible n,(n.factorization q+1) := by
    simp [I,card_sigma]
  have hE : E.card ≤ (externalW n).card := card_image_le
  have h := (card_le_card hsub).trans (card_union_le I E)
  rw [card_image_of_injOn hinj,hI] at h
  omega

/-- Full divisor-count bound, not a prime-power or squarefree truncation. -/
theorem full_divisor_count {n : ℕ} (hn : 1 < n) (hpow : (2^n-1).Powerful) :
    n.divisors.card-1 ≤
      (∑ q ∈ eligible n,(n.factorization q+1)) + (externalW n).card := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n,hn0⟩
  have h := full_packing hn0 hpow (n.divisors.erase 1) (fun d hd => by
    obtain ⟨hne,hm⟩ := mem_erase.mp hd
    obtain ⟨hdiv,_⟩ := Nat.mem_divisors.mp hm
    have hd0 : d ≠ 0 := fun h => hn0 (Nat.zero_dvd.mp (h ▸ hdiv))
    exact ⟨by omega,hdiv⟩)
  rwa [card_erase_of_mem h1] at h

/-- The least prime of the exponent is absent from the entire eligible
reservoir. This is stronger than merely dropping its first slot. -/
theorem least_not_eligible {n : ℕ} (hn : n ≠ 0) (hne : n.primeFactors.Nonempty) :
    n.primeFactors.min' hne ∉ eligible n := by
  classical
  let a := n.primeFactors.min' hne
  intro ha
  unfold eligible at ha
  obtain ⟨hap,ho,hod⟩ := mem_filter.mp ha
  have hp := Nat.prime_of_mem_primeFactors hap
  have h2 : a ≠ 2 := by
    intro h
    have hz : orderOf (2:ZMod a) = 0 := by
      rw [h]
      have H : (2:ZMod 2) = 0 := by decide
      rw [H,orderOf_zero]
    omega
  have he := order_dvd_pred hp h2
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (ne_of_gt ho)
  have hmin : a ≤ r := min'_le _ _ (Nat.mem_primeFactors.mpr
    ⟨hr,hrd.trans hod,hn⟩)
  have hle : r ≤ a-1 := Nat.le_of_dvd (by have := hp.two_le; omega) (hrd.trans he)
  have ha2 := hp.two_le
  omega

/-- A clean parameter-only consequence:
tau(n)-1 + (v_min(n)+1) <= Omega(n)+omega(n)+|W(n)|. -/
theorem divisor_count_excluding_least {n : ℕ} (hn : 1 < n)
    (hpow : (2^n-1).Powerful) (hne : n.primeFactors.Nonempty) :
    n.divisors.card-1 + (n.factorization (n.primeFactors.min' hne)+1) ≤
      (∑ p ∈ n.primeFactors,n.factorization p) + n.primeFactors.card + (externalW n).card := by
  classical
  have hn0 : n ≠ 0 := by omega
  let a := n.primeFactors.min' hne
  have ha : a ∈ n.primeFactors := min'_mem _ _
  have hsub : eligible n ⊆ n.primeFactors.erase a := by
    intro q hq
    refine mem_erase.mpr ⟨?_,?_⟩
    · intro he
      subst q
      exact least_not_eligible hn0 hne hq
    · unfold eligible at hq
      exact (mem_filter.mp hq).1
  have hle : (∑ p ∈ eligible n,(n.factorization p+1)) ≤
      ∑ p ∈ n.primeFactors.erase a,(n.factorization p+1) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum : (∑ p ∈ n.primeFactors.erase a,(n.factorization p+1)) +
      (n.factorization a+1) = ∑ p ∈ n.primeFactors,(n.factorization p+1) :=
    Finset.sum_erase_add _ _ ha
  have htotal : (∑ p ∈ n.primeFactors,(n.factorization p+1)) =
      (∑ p ∈ n.primeFactors,n.factorization p) + n.primeFactors.card := by
    rw [sum_add_distrib]
    simp
  rw [htotal] at hsum
  change n.divisors.card-1 + (n.factorization a+1) ≤
      (∑ p ∈ n.primeFactors,n.factorization p) + n.primeFactors.card + (externalW n).card
  have h := full_divisor_count hn hpow
  omega

#print axioms C_gt_one
#print axioms full_order_factorization
#print axioms full_slot_unique
#print axioms order_divides_index
#print axioms requires_smaller_prime
#print axioms external_wieferich
#print axioms full_packing
#print axioms full_divisor_count
#print axioms least_not_eligible
#print axioms divisor_count_excluding_least
end Erdos936.FullDivisorPacking
