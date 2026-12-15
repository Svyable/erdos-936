import CyclotomicCubic
import DyadicPrimeLayer

namespace Erdos936.CyclotomicCubic

open Erdos936.LargestPrimeDescent

/-- The elementary dyadic square-gap theorem discharges the previously
explicit nonsquare premise for every prime and every layer. -/
theorem all_layer_nonsquare {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nonsquare (layer p k) :=
  DyadicSquareGap.prime_layer_nonsquare hp k

/-- No nonsquare or Wieferich conjecture is assumed in this witness theorem. -/
theorem unconditional_layer_cubic_witness {n p k : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hd : p^(k+1) ∣ n)
    (hbound : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p^(k+1))
    (h : (2^n-1).Powerful) :
    ∃ q : ℕ, q.Prime ∧ p^(k+1) < q ∧ p^(k+1) ∣ q-1 ∧
      q^3 ∣ layer p k ∧ q^3 ∣ 2^(q-1)-1 :=
  layer_cubic_witness hn hp hd hbound h (all_layer_nonsquare hp k)

/-- Cubic primes occurring in prime-power cyclotomic layers only.
This is narrower than the class of all cubic Wieferich primes. -/
def LayerCubic (q : ℕ) : Prop :=
  q.Prime ∧ ∃ p k : ℕ, p.Prime ∧ q^3 ∣ layer p k

/-- A bound on the restricted cubic class bounds every prime-power
divisor of each nontrivial powerful exponent. -/
theorem exceptional_dvd_factorial_of_bounded_layer_cubic (B : ℕ)
    (hc : ∀ q : ℕ, LayerCubic q → q ≤ B)
    {n : ℕ} (hn : 1 < n) (h : (2^n-1).Powerful) : n ∣ B.factorial := by
  obtain ⟨P,hP,hPd,hmax⟩ := exists_largest_prime hn
  have hn0 : n ≠ 0 := by omega
  have hPB : P ≤ B := by
    obtain ⟨q,hq,hqgt,_,hqC,_⟩ :=
      unconditional_layer_cubic_witness (p:=P) (k:=0) hn0 hP
        (by simpa using hPd) (by simpa using hmax) h
    have hqgt' : P < q := by simpa using hqgt
    exact hqgt'.le.trans (hc q ⟨hq,P,0,hP,hqC⟩)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd B.factorial n).mpr
  intro p j hp hj
  cases j with
  | zero => simp
  | succ k =>
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    by_contra! hgt
    obtain ⟨q,hq,hqgt,_,hqC,_⟩ := unconditional_layer_cubic_witness hn0 hp hj
      (fun r hr hrd => (hmax r hr hrd).trans (hPB.trans hgt.le)) h
    exact (not_lt_of_ge (hc q ⟨hq,p,k,hp,hqC⟩)) (hgt.trans hqgt)

/-- The original eventual statement follows from boundedness of the
restricted class, with an explicit factorial cutoff. -/
theorem eventual_of_bounded_layer_cubic (B : ℕ)
    (hc : ∀ q : ℕ, LayerCubic q → q ≤ B) :
    Erdos936.EventuallyNotPowerful (2 ^ · - 1) := by
  rw [Erdos936.EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨B.factorial+2, ?_⟩
  intro n hn h
  have h1 : 1 < n := by omega
  have hd := exceptional_dvd_factorial_of_bounded_layer_cubic B hc h1 h
  have hle := Nat.le_of_dvd (Nat.factorial_pos B) hd
  omega

/-- Exact one-way frontier: failure of the eventual Mersenne conjecture
forces unbounded cubic primes with prime-power multiplicative order. -/
theorem unbounded_layer_cubic_of_not_eventually
    (h : ¬ Erdos936.EventuallyNotPowerful (2 ^ · - 1)) :
    ∀ B : ℕ, ∃ q : ℕ, B < q ∧ LayerCubic q := by
  intro B
  by_contra! hB
  exact h (eventual_of_bounded_layer_cubic B (fun q hq => by
    by_contra! hgt
    exact hB q hgt hq))

#print axioms all_layer_nonsquare
#print axioms unconditional_layer_cubic_witness
#print axioms exceptional_dvd_factorial_of_bounded_layer_cubic
#print axioms eventual_of_bounded_layer_cubic
#print axioms unbounded_layer_cubic_of_not_eventually
end Erdos936.CyclotomicCubic
