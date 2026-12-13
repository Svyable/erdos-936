import CyclotomicCubicComplete
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-!
# A quantitative packing theorem for cubic Wieferich witnesses

Every prime-power layer of a powerful Mersenne exponent consumes a
distinct prime: either a prime in the exponent support, or an external
cubic Wieferich prime of exact prime-power order. We count this at every
cutoff, not just for the largest prime-power divisor.

The donor is the exact-head certified #19 at
1e76e7c79755f03be7d2a60647e4c23f4c623e2f.
-/

namespace Erdos936.CubicPacking
open Erdos936.CyclotomicCubic Erdos936.LargestPrimeDescent
open Finset
open scoped BigOperators

private theorem mersenne_ne_zero {n : ℕ} (hn : n ≠ 0) :
    2^n-1 ≠ 0 := by
  have h := Nat.lt_two_pow_self (n:=n)
  omega

private theorem layer_ne_zero {p k : ℕ} (hp : p.Prime) : layer p k ≠ 0 := by
  intro h
  have he := layer_mul_old p k
  rw [h,zero_mul] at he
  exact mersenne_ne_zero (pow_ne_zero _ hp.ne_zero) he.symm

/-- Full order isolation against an arbitrary exponent, not just q-1. -/
theorem layer_order_dvd_exponent {p k q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hql : q ∣ layer p k) (hqd : q ∣ 2^d-1) : p^(k+1) ∣ d := by
  have hn : q ∣ 2^(p^(k+1))-1 := by
    rw [← layer_mul_old]
    exact dvd_mul_of_dvd_left hql _
  have hg := Nat.dvd_gcd hn hqd
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hnot : ¬ Nat.gcd (p^(k+1)) d ∣ p^k := by
    intro he
    exact layer_prime_not_old hp hq hql
      (hg.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 he))
  have he := Nat.eq_prime_pow_of_dvd_least_prime_pow hp hnot
    (Nat.gcd_dvd_left (p^(k+1)) d)
  rw [← he]
  exact Nat.gcd_dvd_right _ _

/-- A prime belongs to at most one prime-power layer (even when the
underlying exponent varies). -/
theorem common_layer_prime_unique {p r k j q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (ha : q ∣ layer p k) (hb : q ∣ layer r j) :
    p = r ∧ k = j := by
  have h1 : q ∣ 2^(p^(k+1))-1 := by
    rw [← layer_mul_old]
    exact dvd_mul_of_dvd_left ha _
  have h2 : q ∣ 2^(r^(j+1))-1 := by
    rw [← layer_mul_old]
    exact dvd_mul_of_dvd_left hb _
  have he : p^(k+1) = r^(j+1) := Nat.dvd_antisymm
    (layer_order_dvd_exponent hp hq ha h2)
    (layer_order_dvd_exponent hr hq hb h1)
  have hpd : p ∣ p^(k+1) := dvd_pow_self p (by omega)
  rw [he] at hpd
  have hpr := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpd)
  subst r
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy k j with h|h|h
  · exact False.elim ((Nat.pow_lt_pow_right hp.one_lt (show k+1 < j+1 by omega)).ne he)
  · exact h
  · exact False.elim ((Nat.pow_lt_pow_right hp.one_lt (show j+1 < k+1 by omega)).ne he.symm)

/-- A prime in a layer outside the exponent support has square valuation
already in that layer. No global support bound is required. -/
theorem external_layer_square {n p k q : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hd : p^(k+1) ∣ n)
    (hpow : (2^n-1).Powerful) (hql : q ∣ layer p k) (hqn : ¬ q ∣ n) :
    q^2 ∣ layer p k := by
  obtain ⟨t,ht⟩ := hd
  have hqt : ¬ q ∣ t := by
    intro h
    apply hqn
    rw [ht]
    exact dvd_mul_of_dvd_right h _
  have hnew : q ∣ 2^(p^(k+1))-1 := by
    rw [← layer_mul_old]
    exact dvd_mul_of_dvd_left hql _
  have hM : q ∣ 2^n-1 :=
    hnew.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ⟨t,ht⟩)
  have hs := hpow q (Nat.mem_primeFactors.mpr ⟨hq,hM,mersenne_ne_zero hn⟩)
  rw [ht] at hs
  have hs' := square_transport hq (pow_ne_zero _ hp.ne_zero) hnew hqt hs
  rw [← layer_mul_old] at hs'
  have hc : (q^2).Coprime (2^(p^k)-1) :=
    (hq.coprime_iff_not_dvd.mpr (layer_prime_not_old hp hq hql)).pow_left 2
  exact hc.dvd_of_dvd_mul_right hs'

/-- Each layer consumes either an internal prime or an external cube.
This disjunction retains all prime-power layers, including low ones. -/
theorem layer_internal_or_cube {n p k : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hd : p^(k+1) ∣ n) (hpow : (2^n-1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ q ∣ layer p k ∧ (q ∣ n ∨ q^3 ∣ layer p k) := by
  classical
  by_cases hi : ∃ q : ℕ, q.Prime ∧ q ∣ layer p k ∧ q ∣ n
  · obtain ⟨q,hq,hql,hqn⟩ := hi
    exact ⟨q,hq,hql,Or.inl hqn⟩
  · have hl : (layer p k).Powerful := by
      intro q hq
      obtain ⟨hqP,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      exact external_layer_square hn hp hqP hd hpow hqd
        (fun hqn => hi ⟨q,hqP,hqd,hqn⟩)
    obtain ⟨q,hq,hcube⟩ := powerful_nonsquare_cube (layer_ne_zero hp) hl
      (all_layer_nonsquare hp k)
    exact ⟨q,hq,(dvd_pow_self q (by decide : 3 ≠ 0)).trans hcube,Or.inr hcube⟩

abbrev LayerIndex := Sigma (fun _ : ℕ => ℕ)

/-- Index p^j by (p,j-1); this avoids duplicate prime-power divisors. -/
def layerIndices (n : ℕ) : Finset LayerIndex :=
  n.primeFactors.sigma (fun p => range (n.factorization p))

def indexOrder (a : LayerIndex) : ℕ := a.1^(a.2+1)

theorem layerIndices_card (n : ℕ) :
    (layerIndices n).card = ∑ p ∈ n.primeFactors, n.factorization p := by
  simp [layerIndices,Finset.card_sigma]

private theorem layerIndex_spec {n : ℕ} (hn : n ≠ 0) {a : LayerIndex}
    (ha : a ∈ layerIndices n) :
    a.1.Prime ∧ indexOrder a ∣ n := by
  obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp ha
  have hP := Nat.prime_of_mem_primeFactors hp
  exact ⟨hP,(hP.pow_dvd_iff_le_factorization hn).mpr (mem_range.mp hk)⟩

/-- All restricted cube primes outside n and actually dividing its
Mersenne value to the third power. This is a finite set for n>0. -/
noncomputable def externalCubes (n : ℕ) : Finset ℕ := by
  classical
  exact (2^n-1).primeFactors.filter (fun q => ¬ q ∣ n ∧ q^3 ∣ 2^n-1 ∧ LayerCubic q)

private theorem index_eq_of_prime {a b : LayerIndex} {q : ℕ}
    (ha : a.1.Prime) (hb : b.1.Prime) (hq : q.Prime)
    (hqa : q ∣ layer a.1 a.2) (hqb : q ∣ layer b.1 b.2) : a = b := by
  cases a with
  | mk p k =>
    cases b with
    | mk r j =>
      obtain ⟨he,hk⟩ := common_layer_prime_unique ha hb hq hqa hqb
      change p = r at he
      change k = j at hk
      subst r
      subst j
      rfl

/-- The threshold packing inequality holds for every subfamily of
prime-power divisors whose orders are at least the threshold T. -/
theorem threshold_packing {n : ℕ} (hn : n ≠ 0) (hpow : (2^n-1).Powerful)
    (T : ℕ) (S : Finset LayerIndex) (hS : S ⊆ layerIndices n)
    (hT : ∀ a ∈ S, T ≤ indexOrder a) :
    S.card ≤ (n.primeFactors.filter (fun q => T < q)).card +
      ((externalCubes n).filter (fun q => T < q)).card := by
  classical
  have H (a : LayerIndex) (ha : a ∈ S) :
      ∃ q : ℕ, q.Prime ∧ q ∣ layer a.1 a.2 ∧
        (q ∣ n ∨ q^3 ∣ layer a.1 a.2) :=
    layer_internal_or_cube hn (layerIndex_spec hn (hS ha)).1
      (layerIndex_spec hn (hS ha)).2 hpow
  let f : LayerIndex → ℕ := fun a => if ha : a ∈ S then Classical.choose (H a ha) else 0
  have hf (a : LayerIndex) (ha : a ∈ S) :
      (f a).Prime ∧ f a ∣ layer a.1 a.2 ∧
        (f a ∣ n ∨ (f a)^3 ∣ layer a.1 a.2) := by
    simp only [f,dite_eq_left ha]
    exact Classical.choose_spec (H a ha)
  have hinj : Set.InjOn f (↑S : Set LayerIndex) := by
    intro a ha b hb he
    have hA := hf a ha
    have hB := hf b hb
    rw [← he] at hB
    exact index_eq_of_prime (layerIndex_spec hn (hS ha)).1
      (layerIndex_spec hn (hS hb)).1 hA.1 hA.2.1 hB.2.1
  have hsub : S.image f ⊆
      n.primeFactors.filter (fun q => T < q) ∪
        (externalCubes n).filter (fun q => T < q) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨hP,hL,hI⟩ := hf a ha
    obtain ⟨hp,hd⟩ := layerIndex_spec hn (hS ha)
    have hgt : T < f a := (hT a ha).trans_lt (layer_prime_gt_order hp hP hL)
    by_cases hqn : f a ∣ n
    · exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hP,hqn,hn⟩,hgt⟩)
    · have hc := hI.resolve_left hqn
      have hC : (f a)^3 ∣ 2^(indexOrder a)-1 := by
        unfold indexOrder
        rw [← layer_mul_old]
        exact dvd_mul_of_dvd_left hc _
      have hM := hC.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
      have hmem : f a ∈ (2^n-1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hP,(dvd_pow_self _ (by decide : 3 ≠ 0)).trans hM,mersenne_ne_zero hn⟩
      have hext : f a ∈ externalCubes n := by
        unfold externalCubes
        exact mem_filter.mpr ⟨hmem,hqn,hM,⟨hP,a.1,a.2,hp,hc⟩⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hext,hgt⟩)
  calc
    S.card = (S.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _

/-- At every cutoff, the number of high layers is bounded by the two
available prime reservoirs above that same cutoff. -/
theorem tail_packing {n : ℕ} (hn : n ≠ 0) (hpow : (2^n-1).Powerful)
    (T : ℕ) :
    ((layerIndices n).filter (fun a => T ≤ indexOrder a)).card ≤
      (n.primeFactors.filter (fun q => T < q)).card +
        ((externalCubes n).filter (fun q => T < q)).card :=
  threshold_packing hn hpow T _ (filter_subset _ _)
    (fun _ ha => (mem_filter.mp ha).2)

/-- Global count: at least Omega(n)-omega(n)+1 distinct external cubic
primes are forced. The least prime of n cannot pay for any layer. -/
theorem global_cubic_count {n : ℕ} (hn : 1 < n) (hpow : (2^n-1).Powerful) :
    (∑ p ∈ n.primeFactors, n.factorization p) + 1 ≤
      n.primeFactors.card + (externalCubes n).card := by
  classical
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p,hp,hpd,_⟩ := exists_largest_prime hn
  have hne : n.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,hn0⟩⟩
  let a := n.primeFactors.min' hne
  have ha : a ∈ n.primeFactors := min'_mem _ _
  have hT (b : LayerIndex) (hb : b ∈ layerIndices n) : a ≤ indexOrder b := by
    have hp := Nat.prime_of_mem_primeFactors (mem_sigma.mp hb).1
    have hle : a ≤ b.1 := min'_le _ _ (mem_sigma.mp hb).1
    exact hle.trans (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self b.1 (by omega)))
  have h := threshold_packing hn0 hpow a (layerIndices n) (fun _ h => h) hT
  have hsub : n.primeFactors.filter (fun q => a < q) ⊆ n.primeFactors.erase a := by
    intro q hq
    obtain ⟨hm,hl⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨ne_of_gt hl,hm⟩
  have hcard := card_le_card hsub
  have he := card_erase_add_one ha
  have hc := card_filter_le (externalCubes n) (fun q => a < q)
  rw [layerIndices_card] at h
  omega

/-- In particular, each layer of the largest prime contributes a
distinct external cube above that prime. -/
theorem largest_prime_ray_count {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpn : p ∣ n)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p)
    (hpow : (2^n-1).Powerful) :
    n.factorization p ≤ ((externalCubes n).filter (fun q => p < q)).card := by
  classical
  let S : Finset LayerIndex := ({p} : Finset ℕ).sigma (fun _ => range (n.factorization p))
  have hS : S ⊆ layerIndices n := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_sigma.mp ha
    have he : a.1 = p := mem_singleton.mp h1
    apply mem_sigma.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨he ▸ hp,he ▸ hpn,hn⟩,?_⟩
    simpa [he] using h2
  have hT (a : LayerIndex) (ha : a ∈ S) : p ≤ indexOrder a := by
    have he : a.1 = p := mem_singleton.mp (mem_sigma.mp ha).1
    unfold indexOrder
    rw [he]
    exact Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
  have h := threshold_packing hn hpow p S hS hT
  have hcard : S.card = n.factorization p := by simp [S,Finset.card_sigma]
  have hzero : (n.primeFactors.filter (fun q => p < q)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hm,hl⟩ := mem_filter.mp hq
    obtain ⟨hP,hd,_⟩ := Nat.mem_primeFactors.mp hm
    exact (not_lt_of_ge (hmax q hP hd)) hl
  rw [hcard,hzero] at h
  simpa using h

/-- The excess multiplicity of the exponent is paid entirely by
external cubic primes. This is the subtraction-free count in its
most useful normalized form. -/
theorem excess_multiplicity_bound {n : ℕ} (hn : 1 < n)
    (hpow : (2^n-1).Powerful) :
    (∑ p ∈ n.primeFactors, (n.factorization p - 1)) + 1 ≤
      (externalCubes n).card := by
  have hn0 : n ≠ 0 := by omega
  have h := global_cubic_count hn hpow
  have he : (∑ p ∈ n.primeFactors, n.factorization p) =
      (∑ p ∈ n.primeFactors, (n.factorization p - 1)) + n.primeFactors.card := by
    calc
      _ = ∑ p ∈ n.primeFactors, ((n.factorization p - 1) + 1) := by
        apply sum_congr rfl
        intro p hp
        have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
          (Nat.dvd_of_mem_primeFactors hp)
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  omega

/-- A uniform bound on the number of external cubic primes bounds
each individual valuation of the exceptional exponent. -/
theorem each_valuation_le_external_count {n p : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hpn : p ∣ n) (hpow : (2^n-1).Powerful) :
    n.factorization p ≤ (externalCubes n).card := by
  have hn0 : n ≠ 0 := by omega
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩
  have hs : n.factorization p - 1 ≤ ∑ q ∈ n.primeFactors, (n.factorization q - 1) :=
    single_le_sum (fun q _ => Nat.zero_le (n.factorization q - 1)) hm
  have h := excess_multiplicity_bound hn hpow
  omega

/-- Two external cubic primes are compulsory as soon as a prime square
divides the exponent. This is not a finite computational assertion. -/
theorem repeated_exponent_prime_forces_two {n p : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hsq : p^2 ∣ n) (hpow : (2^n-1).Powerful) :
    2 ≤ (externalCubes n).card := by
  have hn0 : n ≠ 0 := by omega
  have he := (hp.pow_dvd_iff_le_factorization hn0).mp hsq
  exact he.trans (each_valuation_le_external_count hn hp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq) hpow)

#print axioms layer_order_dvd_exponent
#print axioms common_layer_prime_unique
#print axioms external_layer_square
#print axioms layer_internal_or_cube
#print axioms layerIndices_card
#print axioms threshold_packing
#print axioms tail_packing
#print axioms global_cubic_count
#print axioms largest_prime_ray_count
#print axioms excess_multiplicity_bound
#print axioms each_valuation_le_external_count
#print axioms repeated_exponent_prime_forces_two
end Erdos936.CubicPacking
