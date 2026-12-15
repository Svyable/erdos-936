import DyadicRepunit

namespace Erdos936.DyadicSquareGap
open Finset
open scoped BigOperators

theorem odd_length_base_two (m : ℕ) (hm : m ≠ 0) :
    ¬ ∃ y : ℕ, repunit m 2 = y^2 := by
  have hg := geom_sum_mul_of_one_le (x:=(2:ℕ)) (by decide) (2*m+1)
  have he : repunit m 2 = 2^(2*m+1)-1 := by simpa [repunit] using hg
  have hpow : (2:ℕ)^(2*m+1) = 4*2^(2*m-1) := by
    rw [show 2*m+1 = 2+(2*m-1) by omega,pow_add]
    norm_num
  have hpos : 0 < (2:ℕ)^(2*m-1) := by positivity
  have hmod : repunit m 2 % 4 = 3 := by
    rw [he,hpow]
    omega
  rintro ⟨y,hy⟩
  rw [hy,Nat.pow_mod] at hmod
  have hy4 : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  rcases hy4 with h|h|h|h <;> rw [h] at hmod <;> norm_num at hmod

theorem odd_length_dyadic (m a : ℕ) (hm : m ≠ 0) (ha : 2*m+1 ≤ a) :
    ¬ ∃ y : ℕ, repunit m (2^a) = y^2 := by
  have he : (4:ℕ)^m = 2^(2*m) := by rw [pow_mul]; rfl
  have hd : 4^m ∣ (2:ℕ)^a := by
    rw [he]
    exact pow_dvd_pow 2 (by omega)
  have hb : (2:ℕ)^(2*m+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
  rw [pow_succ,← he] at hb
  have hD : 4 ≤ (4:ℕ)^m :=
    Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self 4 hm)
  exact repunit_nonsquare m (2^a) hm hd (by omega)

private theorem square_gap' {m x : ℕ} (hl : x^2 < m) (hu : m < (x+1)^2) :
    ¬ ∃ y : ℕ, m = y^2 := by
  rintro ⟨y,hy⟩
  rw [hy] at hl hu
  have h1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hl
  have h2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hu
  omega

theorem two_prime_layer (k : ℕ) :
    ¬ ∃ y : ℕ, (∑ i ∈ range 2,(2^(2^k):ℕ)^i) = y^2 := by
  cases k with
  | zero =>
    apply square_gap' (x:=1) <;> decide
  | succ k =>
    let x : ℕ := 2^(2^k)
    have hx : 0 < x := by dsimp [x]; positivity
    have he : (2:ℕ)^(2^(k+1)) = x^2 := by
      dsimp [x]
      rw [pow_succ 2 k,pow_mul]
    have hv : (∑ i ∈ range 2,(2^(2^(k+1)):ℕ)^i) = x^2+1 := by
      rw [he]
      simp [sum_range_succ,add_comm]
    apply square_gap' (x:=x)
    · rw [hv]; omega
    · rw [hv]; nlinarith

/-- All prime-power cyclotomic layers at base two are nonsquare, without
a Ljunggren premise or a finite set of allowed primes. -/
theorem prime_layer_nonsquare {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ ∃ y : ℕ, (∑ i ∈ range p,(2^(p^k):ℕ)^i) = y^2 := by
  by_cases h2 : p = 2
  · subst p
    exact two_prime_layer k
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr h2
  have hp2 := hp.two_le
  obtain ⟨m,hm⟩ : ∃ m : ℕ, p = 2*m+1 := ⟨p/2,by omega⟩
  have hm0 : m ≠ 0 := by omega
  cases k with
  | zero =>
    rw [pow_zero,pow_one,hm]
    exact odd_length_base_two m hm0
  | succ k =>
    have hp_le : p ≤ p^(k+1) :=
      Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by omega))
    have hA : 2*m+1 ≤ p^(k+1) := by omega
    have H := odd_length_dyadic m (p^(k+1)) hm0 hA
    unfold repunit at H
    rw [← hm] at H
    exact H

#print axioms odd_length_base_two
#print axioms odd_length_dyadic
#print axioms two_prime_layer
#print axioms prime_layer_nonsquare
end Erdos936.DyadicSquareGap
