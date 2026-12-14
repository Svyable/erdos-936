import FullDivisorPacking
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Primitive-layer gap bridge for the Mersenne branch of Erdős 936

Classical cyclotomic valuation and a new application to the same-endpoint
Wieferich count. The Bang--Zsigmondy existence input is explicitly isolated
until its proof is transported to this repository's pinned toolchain.
-/

namespace Erdos936.PrimitiveGap

open Erdos936.CompositePacking Erdos936.FullDivisorPacking
open Finset
open scoped BigOperators

private theorem mersenne_ne_zero {n : ℕ} (hn : n ≠ 0) :
    2^n-1 ≠ 0 := by
  have h := Nat.lt_two_pow_self (n:=n)
  omega

private theorem odd_layer_prime {q d : ℕ} (hd : 1 < d) (hqc : q ∣ C d) :
    q ≠ 2 := by
  intro h
  subst q
  have hz := (ZMod.natCast_eq_zero_iff (C d) 2).mpr hqc
  rw [eval_cast_C] at hz
  have he : (2:ZMod 2) = 0 := by decide
  rw [he,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.cyclotomic_coeff_zero _ hd] at hz
  exact one_ne_zero hz

theorem order_dvd_pred {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    orderOf (2:ZMod q) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (2:ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

/-- A cyclotomic factor and the Mersenne value at a proper divisor
occupy disjoint factors of the same product. -/
theorem layer_mul_proper_dvd {d t : ℕ} (ht : t ≠ 0) (htd : t ∣ d)
    (hlt : t < d) : C d * (2^t-1) ∣ 2^d-1 := by
  have hd : d ≠ 0 := by omega
  have hm : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hd⟩
  have hsub : t.divisors ⊆ d.divisors.erase d := by
    intro e he
    obtain ⟨het,_⟩ := Nat.mem_divisors.mp he
    have hne : e ≠ d := by
      intro h
      subst e
      exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) het)
    exact mem_erase.mpr ⟨hne,Nat.mem_divisors.mpr ⟨het.trans htd,hd⟩⟩
  rw [← C_prod ht,← C_prod hd,← Finset.mul_prod_erase _ _ hm]
  exact Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ hsub)

/-- The exact characteristic-stripped order implies every imprimitive
prime is the largest prime divisor of the index. -/
theorem imprimitive_largest {q d : ℕ} (hq : q.Prime) (hd : 1 < d)
    (hqd : q ∣ d) (hqc : q ∣ C d) :
    ∀ r : ℕ, r.Prime → r ∣ d → r ≤ q := by
  intro r hr hrd
  have he := full_order_factorization hq (by omega : d ≠ 0) hqc
  rw [he] at hrd
  rcases hr.dvd_mul.mp hrd with h|h
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
  · have h1 := order_dvd_pred hq (odd_layer_prime hd hqc)
    have hpos : 0 < q-1 := by have := hq.two_le; omega
    exact (Nat.le_of_dvd hpos (h.trans h1)).trans (Nat.sub_le _ _)

/-- An imprimitive prime occurs to the first power only. The proof
compares one LTE step with the disjoint cyclotomic product. -/
theorem imprimitive_not_square {q d : ℕ} (hq : q.Prime) (hd : 1 < d)
    (hqd : q ∣ d) (hqc : q ∣ C d) : ¬ q^2 ∣ C d := by
  let : Fact q.Prime := ⟨hq⟩
  let o := orderOf (2:ZMod q)
  have hq2 := odd_layer_prime hd hqc
  have ho : o ∣ q-1 := order_dvd_pred hq hq2
  have hpos : 0 < q-1 := by have := hq.two_le; omega
  have ho0 : o ≠ 0 := (Nat.pos_of_dvd_of_pos ho hpos).ne'
  have hv : 0 < d.factorization q :=
    hq.factorization_pos_of_dvd (by omega) hqd
  obtain ⟨j,hj⟩ : ∃ j : ℕ, d.factorization q = j+1 := ⟨d.factorization q-1,by omega⟩
  let t := q^j*o
  have ht : t ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne_zero) ho0
  have he : d = q*t := by
    calc
      d = q^(d.factorization q)*o := full_order_factorization hq (by omega) hqc
      _ = q*t := by rw [hj,pow_succ']; rfl
  have htd : t ∣ d := ⟨q,by rw [he,mul_comm]⟩
  have hlt : t < d := by
    rw [he]
    have hh : 2*t ≤ q*t := Nat.mul_le_mul_right _ hq.two_le
    omega
  have hqt : q ∣ 2^t-1 := by
    have hz : (2:ZMod q)^t = 1 := by
      unfold t
      rw [mul_comm,pow_mul]
      change ((2:ZMod q)^orderOf (2:ZMod q))^(q^j) = 1
      rw [pow_orderOf_eq_one,one_pow]
    have hm : 1 ≡ 2^t [MOD q] :=
      (ZMod.natCast_eq_natCast_iff 1 (2^t) q).mp (by simpa using hz.symm)
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hm
  have hnot : ¬ q ∣ 2^t := fun h => hq2
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have hD0 := mersenne_ne_zero (by omega : d ≠ 0)
  have hT0 := mersenne_ne_zero ht
  have hLTE := Nat.emultiplicity_pow_sub_pow hq (hq.odd_of_ne_two hq2)
    (x:=2^t) (y:=1) hqt hnot q
  rw [one_pow,← pow_mul,mul_comm t q,← he] at hLTE
  have hval : padicValNat q (2^d-1) = padicValNat q (2^t-1)+1 := by
    apply ENat.coe_injective
    rw [Nat.cast_add,Nat.cast_one,padicValNat_eq_emultiplicity hD0,
      padicValNat_eq_emultiplicity hT0,hLTE]
    have hself : emultiplicity q q = 1 := by
      rw [← padicValNat_eq_emultiplicity hq.ne_zero,padicValNat_self]
      rfl
    rw [hself]
  have hdiv := layer_mul_proper_dvd ht htd hlt
  have hfac := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (C_pos d).ne' hT0) hD0).mpr hdiv q
  rw [Nat.factorization_mul (C_pos d).ne' hT0,Finsupp.add_apply,
    Nat.factorization_def (C d) hq,Nat.factorization_def (2^t-1) hq,
    Nat.factorization_def (2^d-1) hq] at hfac
  intro hsq
  have hs := (padicValNat_dvd_iff_le (C_pos d).ne').mp hsq
  omega

/-- If a cyclotomic layer lacks primitive primes, its value is exactly
the largest prime factor of the index, never a higher power. -/
theorem nonprimitive_layer_is_prime {d : ℕ} (hd : 1 < d)
    (hno : ∀ q : ℕ, q.Prime → q ∣ C d → q ∣ d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ C d = q ∧
      ∀ r : ℕ, r.Prime → r ∣ d → r ≤ q := by
  obtain ⟨q,hq,hqc⟩ := Nat.exists_prime_and_dvd (ne_of_gt (C_gt_one hd))
  have hqd := hno q hq hqc
  have hmax := imprimitive_largest hq hd hqd hqc
  have hC0 := (C_pos d).ne'
  have hmem : q ∈ (C d).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqc,hC0⟩
  have hset : (C d).primeFactors = {q} := by
    ext r
    constructor
    · intro hr
      obtain ⟨hrp,hrc,_⟩ := Nat.mem_primeFactors.mp hr
      have hrd := hno r hrp hrc
      have h1 := hmax r hrp hrd
      have h2 := imprimitive_largest hrp hd hrd hrc q hq hqd
      exact mem_singleton.mpr (Nat.le_antisymm h1 h2)
    · intro hr
      rw [mem_singleton.mp hr]
      exact hmem
  have h1 := (hq.pow_dvd_iff_le_factorization hC0).mp
    (by simpa using hqc : q^1 ∣ C d)
  have h2 : ¬ 2 ≤ (C d).factorization q :=
    fun h => imprimitive_not_square hq hd hqd hqc
      ((hq.pow_dvd_iff_le_factorization hC0).mpr h)
  have hv : (C d).factorization q = 1 := by omega
  refine ⟨q,hq,hqd,?_,hmax⟩
  calc
    C d = ∏ r ∈ (C d).primeFactors,r^(C d).factorization r :=
      Nat.prod_primeFactors_pow_factorization hC0
    _ = q := by rw [hset,prod_singleton,hv,pow_one]

/-- The precise classical existence input needed for the packing leap. -/
def BaseTwoPrimitive : Prop :=
  ∀ d : ℕ, 1 < d → d ≠ 6 → ∃ q : ℕ, q.Prime ∧ q ∣ C d ∧ ¬ q ∣ d

/-- Distinct primitive layers require distinct primes. In particular
no valuation slots beyond the first can be used. -/
theorem primitive_packing {n : ℕ} (hn : n ≠ 0) (hpow : (2^n-1).Powerful)
    (S : Finset ℕ) (hS : ∀ d ∈ S, 1 < d ∧ d ∣ n)
    (hP : ∀ d ∈ S, ∃ q : ℕ, q.Prime ∧ q ∣ C d ∧ ¬ q ∣ d) :
    S.card ≤ (eligible n).card + (externalW n).card := by
  classical
  let f : ℕ → ℕ := fun d => if hd : d ∈ S then Classical.choose (hP d hd) else 0
  have hf (d : ℕ) (hd : d ∈ S) :
      (f d).Prime ∧ f d ∣ C d ∧ ¬ f d ∣ d := by
    simp only [f,dite_eq_left hd]
    exact Classical.choose_spec (hP d hd)
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    have hA := hf a ha
    have hB := hf b hb
    rw [← he] at hB
    exact (primitive_order hA.1 hA.2.2 hA.2.1).symm.trans
      (primitive_order hB.1 hB.2.2 hB.2.1)
  have hsub : S.image f ⊆ eligible n ∪ externalW n := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    obtain ⟨hP,hC,hnot⟩ := hf d hd
    obtain ⟨hd1,hdn⟩ := hS d hd
    have ho := primitive_order hP hnot hC
    by_cases hqn : f d ∣ n
    · apply mem_union_left
      unfold eligible
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hP,hqn,hn⟩,ho.symm ▸ hd1,ho.symm ▸ hdn⟩
    · obtain ⟨_,_,hw⟩ := external_wieferich hn hdn hd1 hP hqn hC hpow
      have hM : f d ∣ 2^n-1 := by
        rw [← C_prod hn]
        exact hC.trans (dvd_prod_of_mem C (Nat.mem_divisors.mpr ⟨hdn,hn⟩))
      apply mem_union_right
      unfold externalW
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hP,hM,mersenne_ne_zero hn⟩,
        hqn,hw,ho.symm ▸ hdn⟩
  calc
    S.card = (S.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _

/-- At the same endpoint, every divisor larger than the exponent's
prime support has its own external Wieferich prime larger than the
divisor, provided it has a primitive prime. -/
theorem high_primitive_external {n d P : ℕ} (hn : n ≠ 0) (hd : 1 < d)
    (hdn : d ∣ n) (hpow : (2^n-1).Powerful)
    (hbound : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ P) (hlarge : P ≤ d)
    (hprim : ∃ q : ℕ, q.Prime ∧ q ∣ C d ∧ ¬ q ∣ d) :
    ∃ q : ℕ, q.Prime ∧ d < q ∧ ¬ q ∣ n ∧
      orderOf (2:ZMod q) = d ∧ q^2 ∣ C d ∧ q^2 ∣ 2^(q-1)-1 := by
  obtain ⟨q,hq,hqc,hqd⟩ := hprim
  have ho := primitive_order hq hqd hqc
  have hdiv : d ∣ q-1 := ho ▸ order_dvd_pred hq (odd_layer_prime hd hqc)
  have hqgt : d < q := (Nat.le_of_dvd (by have := hq.two_le; omega) hdiv).trans_lt
    (by have := hq.two_le; omega)
  have hnot : ¬ q ∣ n := fun h => (not_lt_of_ge (hbound q hq h).trans hlarge) hqgt
  obtain ⟨_,hS,hW⟩ := external_wieferich hn hdn hd hq hnot hqc hpow
  exact ⟨q,hq,hqgt,hnot,ho,hS,hW⟩

/-- With the classical base-two primitive-divisor existence theorem,
the ordinary Wieferich demand loses all internal multiplicity slots.
The at-most-one loss accounts for d=6, exactly. -/
theorem divisor_count_primitive {n : ℕ} (hn : 1 < n)
    (hpow : (2^n-1).Powerful) (hBZ : BaseTwoPrimitive) :
    n.divisors.card - 1 - (if 6 ∣ n then 1 else 0) ≤
      n.primeFactors.card - 1 + (externalW n).card := by
  classical
  have hn0 : n ≠ 0 := by omega
  let S := (n.divisors.erase 1).erase 6
  have hS (d : ℕ) (hd : d ∈ S) : 1 < d ∧ d ∣ n := by
    obtain ⟨_,hne,hm⟩ := mem_erase.mp hd
    obtain ⟨hdiv,_⟩ := Nat.mem_divisors.mp hm
    have hd0 : d ≠ 0 := fun h => hn0 (Nat.zero_dvd.mp (h ▸ hdiv))
    exact ⟨by omega,hdiv⟩
  have h := primitive_packing hn0 hpow S hS
    (fun d hd => hBZ d (hS d hd).1 (mem_erase.mp hd).1)
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n,hn0⟩
  have hc : S.card = n.divisors.card-1-(if 6 ∣ n then 1 else 0) := by
    by_cases h6 : 6 ∣ n
    · have hmem : 6 ∈ n.divisors.erase 1 :=
        mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr ⟨h6,hn0⟩⟩
      simp [S,card_erase_of_mem hmem,card_erase_of_mem h1,h6]
    · have hmem : 6 ∉ n.divisors.erase 1 :=
        fun hm => h6 (Nat.mem_divisors.mp (mem_erase.mp hm).2).1
      simp [S,erase_eq_of_notMem hmem,card_erase_of_mem h1,h6]
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn)
  have hne : n.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩⟩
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
  have hle := card_le_card hsub
  rw [card_erase_of_mem ha] at hle
  rw [hc] at h
  omega

#print axioms layer_mul_proper_dvd
#print axioms imprimitive_largest
#print axioms imprimitive_not_square
#print axioms nonprimitive_layer_is_prime
#print axioms primitive_packing
#print axioms high_primitive_external
#print axioms divisor_count_primitive

end Erdos936.PrimitiveGap
