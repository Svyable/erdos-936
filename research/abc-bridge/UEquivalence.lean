import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The squarefree kernel of `2^n - 1` and non-Wieferich primes

Separate reusable lemma, **not** part of the Rotkiewicz Palomar submission
(which keeps the exact Formal Conjectures statement only).

Define
`U n = ∏_{v_p(2^n - 1) = 1} p`,
the product of the primes occurring to exactly the first power in `2^n - 1`,
as a product over a subset of the prime factors.  This definition is harmless
at `n = 0`: `2^0 - 1 = 0` has no prime factors, so `U 0 = 1`, and `0` never
enters a valuation argument (every valuation step below assumes `2^n - 1 ≠ 0`,
i.e. `n ≥ 1`, or derives it from a prime dividing `2^n - 1` to the first power
only).

Main results:

* `UEquivalence.primeFactors_U`: the prime factors of `U n` are exactly
  `{p prime | v_p(2^n - 1) = 1}`.
* Every prime factor of `U n` is non-Wieferich (lifting the exponent:
  a Wieferich prime dividing `2^n - 1` divides it squared).
* Every odd non-Wieferich prime `p` divides `U (p - 1)` (Fermat gives
  `p ∣ 2^(p-1) - 1`; non-Wieferich is `p^2 ∤ 2^(p-1) - 1` by definition).
  (Equivalently, in order language, `p` is Wieferich iff
  `ord_{p^2}(2) = ord_p(2)`; that formulation is recorded here only, the
  proof below uses divisibility directly.)
* `UEquivalence.unbounded_U_iff`: `U` is unbounded
  (`∀ B, ∃ n, B < U n`) iff there are infinitely many non-Wieferich primes.

Bridge reading.  Rotkiewicz's route: at squarefree indices `U n = 2^n - 1`,
so infinitely many squarefree Mersenne numbers make `U` unbounded.
Erdős #936 (Mersenne variant) asks only that `U n > 1` eventually
(`UEquivalence.eventuallyNotPowerful_mersenne_iff`, exact for `n ≥ 2`,
so the eventual statement is unchanged by the `n = 0` convention);
its extra move is choosing exponents that force any proposed finite list
of witnesses to occur squared.  Same arithmetic, different routes.
-/

/-- Copied verbatim from Formal Conjectures
`FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
@[mk_iff]
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/-- Copied verbatim from Formal Conjectures. -/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace UEquivalence

open Filter

/-- The product of the primes occurring to exactly the first power in
`2^n - 1`.  Defined as a product over a subset of the prime factors, so
`U 0 = 1` (as `2^0 - 1 = 0` has no prime factors) and `U 1 = 1`. -/
def U (n : ℕ) : ℕ :=
  ∏ p ∈ (2 ^ n - 1).primeFactors.filter (fun p => padicValNat p (2 ^ n - 1) = 1), p

/-- If `p` is an odd Wieferich prime dividing `2^m - 1`, then `p^2` divides
`2^m - 1`.  (Lifting the exponent; copied from the Rotkiewicz/AbcBridge
drafts.) -/
lemma sq_dvd_of_wieferich {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : IsWieferichPrime p) (hdvd : p ∣ 2 ^ m - 1) : p ^ 2 ∣ 2 ^ m - 1 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hnd2 : ∀ k, ¬ p ∣ 2 ^ k := fun k h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hferm : p ∣ 2 ^ (p - 1) - 1 := (dvd_pow_self p two_ne_zero).trans hw.sq_dvd_pow_sub_one
  have e1 := Nat.emultiplicity_pow_sub_pow hp hodd (x := 2 ^ m) (y := 1) hdvd (hnd2 m) (p - 1)
  have e2 := Nat.emultiplicity_pow_sub_pow hp hodd (x := 2 ^ (p - 1)) (y := 1) hferm
    (hnd2 _) m
  have hz : emultiplicity p (p - 1) = 0 :=
    emultiplicity_eq_zero.mpr (Nat.not_dvd_of_pos_of_lt hp1 (by omega))
  have hcomm : (2 ^ m) ^ (p - 1) = (2 ^ (p - 1)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [one_pow, hz, add_zero, hcomm] at e1
  rw [one_pow, e1] at e2
  have hw2 : ((2 : ℕ) : ℕ∞) ≤ emultiplicity p (2 ^ (p - 1) - 1) :=
    pow_dvd_iff_le_emultiplicity.mp hw.sq_dvd_pow_sub_one
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [e2]
  exact hw2.trans le_self_add

lemma U_pos (n : ℕ) : 0 < U n :=
  Finset.prod_pos fun _p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- The prime factors of `U n` are exactly the primes occurring to the first
power in `2^n - 1`. -/
theorem primeFactors_U (n : ℕ) :
    (U n).primeFactors =
      (2 ^ n - 1).primeFactors.filter (fun p => padicValNat p (2 ^ n - 1) = 1) :=
  Nat.primeFactors_prod fun _p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- Membership in `U n`, in divisibility form.  Holds for every `n`,
including `n = 0` (both sides are then false for prime `p`, since
`p^2 ∣ 2^0 - 1 = 0`). -/
theorem mem_primeFactors_U {p n : ℕ} :
    p ∈ (U n).primeFactors ↔
      p.Prime ∧ p ∣ 2 ^ n - 1 ∧ ¬ p ^ 2 ∣ 2 ^ n - 1 := by
  rw [primeFactors_U]
  constructor
  · intro hp
    obtain ⟨hpf, hval⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpd := Nat.dvd_of_mem_primeFactors hpf
    refine ⟨hpp, hpd, ?_⟩
    intro hsq
    have hne : 2 ^ n - 1 ≠ 0 := by
      rintro h0
      rw [h0] at hpf
      simp at hpf
    have hle : 2 ≤ padicValNat p (2 ^ n - 1) :=
      (padicValNat_dvd_iff_le_of_ne_one hpp.ne_one hne).mp hsq
    omega
  · rintro ⟨hpp, hpd, hnsq⟩
    have hne : 2 ^ n - 1 ≠ 0 := by
      rintro h0
      exact hnsq (h0 ▸ dvd_zero _)
    have hpf : p ∈ (2 ^ n - 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpp, hpd, hne⟩
    refine Finset.mem_filter.mpr ⟨hpf, ?_⟩
    have h1 : 1 ≤ padicValNat p (2 ^ n - 1) :=
      (padicValNat_dvd_iff_le_of_ne_one hpp.ne_one hne).mp (by simpa using hpd)
    have h2 : ¬ 2 ≤ padicValNat p (2 ^ n - 1) := fun hle =>
      hnsq ((padicValNat_dvd_iff_le_of_ne_one hpp.ne_one hne).mpr hle)
    omega

/-- A prime dividing `2^n - 1` to exactly the first power divides `U n`. -/
theorem dvd_U_of_prime_dvd_not_sq_dvd {p n : ℕ} (hp : p.Prime)
    (hpd : p ∣ 2 ^ n - 1) (hnsq : ¬ p ^ 2 ∣ 2 ^ n - 1) : p ∣ U n :=
  Nat.dvd_of_mem_primeFactors (mem_primeFactors_U.mpr ⟨hp, hpd, hnsq⟩)

/-- Every prime factor of `U n` is a non-Wieferich prime. -/
theorem not_wieferich_of_mem_primeFactors_U {p n : ℕ}
    (hp : p ∈ (U n).primeFactors) : p.Prime ∧ ¬ IsWieferichPrime p := by
  obtain ⟨hpp, hpd, hnsq⟩ := mem_primeFactors_U.mp hp
  refine ⟨hpp, fun hw => hnsq ?_⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hne : 2 ^ n - 1 ≠ 0 := by
      rintro h0
      exact hnsq (h0 ▸ dvd_zero _)
    have hn : n ≠ 0 := by
      rintro rfl
      exact hne rfl
    have hodd : Odd (2 ^ n - 1) :=
      Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.mpr ⟨even_two, hn⟩) odd_one
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
  exact sq_dvd_of_wieferich hpp hp2 hw hpd

/-- Every odd non-Wieferich prime `p` divides `U (p - 1)`. -/
theorem dvd_U_pred_of_odd_non_wieferich {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : ¬ IsWieferichPrime p) : p ∣ U (p - 1) := by
  apply dvd_U_of_prime_dvd_not_sq_dvd hp
  · -- Fermat: `p ∣ 2^(p-1) - 1`.
    have hcop : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    have he := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at he
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp he.symm
  · exact fun hsq => hw ⟨hp, hsq⟩

/-- **`U` is unbounded iff there are infinitely many non-Wieferich primes.** -/
theorem unbounded_U_iff :
    (∀ B : ℕ, ∃ n : ℕ, B < U n) ↔
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  constructor
  · intro hunb
    by_contra hfin
    rw [Set.not_infinite] at hfin
    set S := hfin.toFinset
    obtain ⟨n, hn⟩ := hunb (∏ p ∈ S.filter Nat.Prime, p)
    have hsub : (U n).primeFactors ⊆ S.filter Nat.Prime := by
      intro p hp
      obtain ⟨hpp, hw⟩ := not_wieferich_of_mem_primeFactors_U hp
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hpp, hw⟩, hpp⟩
    have hdvd : U n ∣ ∏ p ∈ S.filter Nat.Prime, p := by
      rw [U, ← primeFactors_U]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hle := Nat.le_of_dvd
      (Finset.prod_pos fun _p hp => (Finset.mem_filter.mp hp).2.pos) hdvd
    omega
  · intro hinf B
    obtain ⟨p, hpS, hpB⟩ := hinf.exists_gt (max B 2)
    obtain ⟨hpp, hw⟩ := hpS
    have hp2 : p ≠ 2 := by omega
    refine ⟨p - 1, lt_of_lt_of_le (lt_of_le_of_lt (le_max_left B 2) hpB) ?_⟩
    exact Nat.le_of_dvd (U_pos _) (dvd_U_pred_of_odd_non_wieferich hpp hp2 hw)

/-- At squarefree indices, `U n = 2^n - 1` (the Rotkiewicz route). -/
theorem U_eq_mersenne_of_squarefree {n : ℕ} (hsq : Squarefree (mersenne n)) :
    U n = mersenne n := by
  have hfilter :
      (2 ^ n - 1).primeFactors.filter (fun p => padicValNat p (2 ^ n - 1) = 1) =
        (2 ^ n - 1).primeFactors := by
    apply Finset.filter_true_of_mem
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hne : 2 ^ n - 1 ≠ 0 := hsq.ne_zero
    have h1 : 1 ≤ padicValNat p (2 ^ n - 1) :=
      (padicValNat_dvd_iff_le_of_ne_one hpp.ne_one hne).mp (by simpa using hpd)
    have h2 : ¬ 2 ≤ padicValNat p (2 ^ n - 1) := by
      intro hle
      have hsqdvd : p ^ 2 ∣ mersenne n := (padicValNat_dvd_iff_le_of_ne_one hpp.ne_one hne).mpr hle
      have := hsq p (by simpa [sq] using hsqdvd)
      exact hpp.one_lt.ne' (Nat.isUnit_iff.mp this)
    omega
  rw [U, hfilter]
  exact Nat.prod_primeFactors_of_squarefree hsq

/-- Rotkiewicz's theorem, recovered through `U`: infinitely many squarefree
Mersenne numbers make `U` unbounded, hence there are infinitely many
non-Wieferich primes.  (Corollary only; the Palomar submission keeps the
exact Formal Conjectures statement and does not use this file.) -/
theorem infinite_non_wieferich_of_squarefree_mersenne
    (hinf : {n : ℕ | Squarefree (mersenne n)}.Infinite) :
    {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  rw [← unbounded_U_iff]
  intro B
  obtain ⟨n, hnS, hnB⟩ := hinf.exists_gt B
  refine ⟨n, ?_⟩
  rw [U_eq_mersenne_of_squarefree hnS]
  unfold mersenne
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-- Copied from Formal Conjectures `ErdosProblems/936.lean` shape:
`2`-full, i.e. every prime factor occurs at least squared. -/
def Powerful (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, p ^ 2 ∣ m

/-- For `n ≥ 2`, `2^n - 1` is not powerful iff `U n > 1`, exactly. -/
theorem not_powerful_mersenne_iff_U_gt_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ Powerful (2 ^ n - 1) ↔ 1 < U n := by
  constructor
  · intro hnp
    rw [Powerful] at hnp
    push Not at hnp
    obtain ⟨p, hp, hnsq⟩ := hnp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hdvd := dvd_U_of_prime_dvd_not_sq_dvd hpp hpd hnsq
    calc 1 < p := hpp.one_lt
      _ ≤ U n := Nat.le_of_dvd (U_pos n) hdvd
  · intro hU hpow
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (show U n ≠ 1 by omega)
    obtain ⟨-, hpd', hnsq⟩ :=
      mem_primeFactors_U.mp (Nat.mem_primeFactors.mpr ⟨hpp, hpd, (U_pos n).ne'⟩)
    exact hnsq (hpow p (Nat.mem_primeFactors.mpr
      ⟨hpp, hpd', by
        have : 3 ≤ 2 ^ n := by
          calc 3 ≤ 2 ^ 2 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega⟩))

/-- The Erdős #936 Mersenne variant is exactly `U n > 1` eventually.
(The `n = 0` convention for `U` is irrelevant: the equivalence holds from
`n ≥ 2` on.) -/
theorem eventuallyNotPowerful_mersenne_iff :
    (∀ᶠ n : ℕ in atTop, ¬ Powerful (2 ^ n - 1)) ↔
      ∀ᶠ n : ℕ in atTop, 1 < U n := by
  constructor
  · intro h
    filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
    exact (not_powerful_mersenne_iff_U_gt_one hn2).mp hn
  · intro h
    filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
    exact (not_powerful_mersenne_iff_U_gt_one hn2).mpr hn

end UEquivalence

#print axioms UEquivalence.unbounded_U_iff
#print axioms UEquivalence.infinite_non_wieferich_of_squarefree_mersenne
#print axioms UEquivalence.eventuallyNotPowerful_mersenne_iff
