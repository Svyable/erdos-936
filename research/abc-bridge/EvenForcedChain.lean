import ForcedExponentClosure

/-!
# Certified finite even-exponent forced support

Each row (d,q) certifies d divides the accumulated product, q is a new
prime, and q divides 2^d-1 exactly once. The checker is independent of
the discovery search. No infinite-closure or full Erdős 936 claim.

The bounded repeated-squaring helper is adapted verbatim from
Svyable/unsolved-math-lab e3be7a1ec3050f67af0ef0086080ff21f5da7d42,
research/erdos-307-character/CharacterCertificate.lean.
-/

namespace Erdos936.EvenForcedChain

open Erdos936.ForcedExponentClosure

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def modPow : Nat → Nat → Nat → Nat → Nat
  | 0, p, _, _ => 1 % p
  | fuel + 1, p, a, e =>
    let z := modPow fuel p a (e / 2)
    ((z * z) % p * (if e % 2 = 0 then 1 else a % p)) % p

theorem modPow_correct (fuel p a e : Nat) (he : e < 2 ^ fuel) :
    modPow fuel p a e = a ^ e % p := by
  induction fuel generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, modPow]
  | succ fuel ih =>
    have hh : e / 2 < 2 ^ fuel := by
      have hs : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
      omega
    rw [modPow, ih (e / 2) hh]
    have hm : ((a ^ (e / 2) % p) * (a ^ (e / 2) % p)) % p =
        (a ^ (e / 2) * a ^ (e / 2)) % p := (Nat.mul_mod _ _ _).symm
    cases Nat.mod_two_eq_zero_or_one e with
    | inl hz =>
      have heq : e = e / 2 + e / 2 := by omega
      have hp : a ^ e = a ^ (e / 2) * a ^ (e / 2) := by
        calc
          a ^ e = a ^ (e / 2 + e / 2) := congrArg (fun n => a ^ n) heq
          _ = a ^ (e / 2) * a ^ (e / 2) := Nat.pow_add a (e / 2) (e / 2)
      rw [ite_eq_left hz, Nat.mul_one, Nat.mod_mod, hm]
      exact congrArg (fun n => n % p) hp.symm
    | inr ho =>
      have heq : e = (e / 2 + e / 2) + 1 := by omega
      have hn : ¬ e % 2 = 0 := by omega
      have hp : a ^ e = (a ^ (e / 2) * a ^ (e / 2)) * a := by
        calc
          a ^ e = a ^ ((e / 2 + e / 2) + 1) := congrArg (fun n => a ^ n) heq
          _ = a ^ (e / 2 + e / 2) * a := Nat.pow_succ a (e / 2 + e / 2)
          _ = (a ^ (e / 2) * a ^ (e / 2)) * a :=
            congrArg (fun n => n * a) (Nat.pow_add a (e / 2) (e / 2))
      rw [ite_eq_right hn, hm]
      calc
        ((a ^ (e / 2) * a ^ (e / 2)) % p * (a % p)) % p =
            ((a ^ (e / 2) * a ^ (e / 2)) * a) % p :=
          (Nat.mul_mod _ _ _).symm
        _ = a ^ e % p := congrArg (fun n => n % p) hp.symm


def walk (P : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => P
  | (_, q) :: rs => walk (P * q) rs

/-- Each row is checked on exact integers, with a fixed 20-bit exponent cap. -/
def check (P : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (d, q) :: rs =>
    decide (d ≠ 0 ∧ d ∣ P ∧ q.Prime ∧ P.Coprime q ∧ d < 2 ^ (20 : ℕ) ∧
      modPow 20 q 2 d = 1 ∧ modPow 20 (q ^ 2) 2 d ≠ 1) &&
      check (P * q) rs

theorem row_sound {d q : ℕ} (hp : q.Prime) (he : d < 2 ^ (20 : ℕ))
    (h1 : modPow 20 q 2 d = 1) (h2 : modPow 20 (q ^ 2) 2 d ≠ 1) :
    q ∣ 2 ^ d - 1 ∧ ¬ q ^ 2 ∣ 2 ^ d - 1 := by
  have hle : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
  have H : 2 ^ d ≡ 1 [MOD q] := by
    change 2 ^ d % q = 1 % q
    rw [← modPow_correct 20 q 2 d he, Nat.mod_eq_of_lt hp.one_lt]
    exact h1
  refine ⟨(Nat.modEq_iff_dvd' hle).mp H.symm, ?_⟩
  intro hs
  have H' : 1 ≡ 2 ^ d [MOD q ^ 2] := (Nat.modEq_iff_dvd' hle).mpr hs
  change 1 % (q ^ 2) = 2 ^ d % (q ^ 2) at H'
  have hq2 : 1 < q ^ 2 := by nlinarith [hp.two_le]
  rw [Nat.mod_eq_of_lt hq2, ← modPow_correct 20 (q ^ 2) 2 d he] at H'
  exact h2 H'.symm

/-- The row certificate soundness theorem is uniform in the list and seed. -/
theorem check_sound {n P : ℕ} (hn : n ≠ 0) (hp : (2 ^ n - 1).Powerful)
    (hP : P ∣ n) (rows : List (ℕ × ℕ)) (hc : check P rows = true) :
    walk P rows ∣ n := by
  induction rows generalizing P with
  | nil => exact hP
  | cons row rs ih =>
    obtain ⟨d, q⟩ := row
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hd, hdP, hq, hcop, he, h1, h2⟩, htail⟩ := hc
    obtain ⟨hqd, hqs⟩ := row_sound hq he h1 h2
    have hqn := simple_witness_forces hn hd (hdP.trans hP) hq hqd hqs hp
    exact ih (hcop.mul_dvd_of_dvd_of_dvd hP hqn) htail

def rows : List (ℕ × ℕ) :=
  [(2, 3),
   (3, 7),
   (14, 43),
   (7, 127),
   (21, 337),
   (42, 5419),
   (43, 431),
   (258, 1033),
   (381, 2287),
   (762, 3049),
   (43, 9719),
   (381, 15241),
   (337, 18199),
   (674, 21569),
   (5334, 37339),
   (7077, 42463),
   (32514, 130057),
   (381, 349759),
   (38227, 382271),
   (5334, 448057),
   (301, 490631),
   (903, 514711),
   (431, 863),
   (431, 3449),
   (3099, 6199),
   (13722, 13723),
   (2586, 43963),
   (136066, 136067),
   (32018, 160091),
   (29157, 174943),
   (1033, 196271),
   (3099, 198337),
   (15241, 243857),
   (18294, 347587),
   (55599, 444793),
   (15241, 609641),
   (112017, 672103),
   (96054, 672379),
   (390171, 780343),
   (133257, 799543),
   (54597, 873553),
   (490631, 981263),
   (5178, 5179),
   (6898, 6899),
   (6199, 61991),
   (74218, 74219),
   (82338, 82339),
   (10347, 103471),
   (5178, 103561),
   (12398, 136379),
   (196271, 392543),
   (6041, 483281),
   (37109, 519527),
   (290831, 581663),
   (328803, 657607),
   (6199, 743881),
   (12398, 892657),
   (6899, 13799),
   (96586, 96587),
   (61991, 123983),
   (20697, 124183),
   (74219, 148439),
   (108759, 217519),
   (5179, 248593),
   (136379, 272759),
   (144879, 289759),
   (620826, 620827),
   (13799, 441569)]

def coreProduct : ℕ := walk 2 rows

theorem rows_count : rows.length = 68 := by decide

theorem rows_checked : check 2 rows = true := by decide +kernel

theorem even_core_dvd {n : ℕ} (hn : n ≠ 0) (he : 2 ∣ n)
    (hp : (2 ^ n - 1).Powerful) : coreProduct ∣ n :=
  check_sound hn hp he rows rows_checked

/-- M127 is coprime to the 69-prime finite support, checked by the kernel. -/
theorem m127_coprime : coreProduct.Coprime (2 ^ (127 : ℕ) - 1) := by
  decide +kernel

def fullProduct : ℕ := coreProduct * (2 ^ (127 : ℕ) - 1)

theorem even_full_product_dvd {n : ℕ} (hn : n ≠ 0) (he : 2 ∣ n)
    (hp : (2 ^ n - 1).Powerful) : fullProduct ∣ n :=
  m127_coprime.mul_dvd_of_dvd_of_dvd (even_core_dvd hn he hp) (even_chain hn he hp)

theorem product_has_360_digits : 10 ^ (359 : ℕ) ≤ fullProduct ∧
    fullProduct < 10 ^ (360 : ℕ) := by decide +kernel

/-- No positive even exponent below 10^359 can have a powerful Mersenne
value. This is a finite-range theorem, not eventual non-powerfulness. -/
theorem even_powerful_lower_bound {n : ℕ} (hn : n ≠ 0) (he : 2 ∣ n)
    (hp : (2 ^ n - 1).Powerful) : 10 ^ (359 : ℕ) ≤ n :=
  product_has_360_digits.1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (even_full_product_dvd hn he hp))

end Erdos936.EvenForcedChain

#print axioms Erdos936.EvenForcedChain.modPow_correct
#print axioms Erdos936.EvenForcedChain.row_sound
#print axioms Erdos936.EvenForcedChain.check_sound
#print axioms Erdos936.EvenForcedChain.rows_count
#print axioms Erdos936.EvenForcedChain.rows_checked
#print axioms Erdos936.EvenForcedChain.even_core_dvd
#print axioms Erdos936.EvenForcedChain.m127_coprime
#print axioms Erdos936.EvenForcedChain.even_full_product_dvd
#print axioms Erdos936.EvenForcedChain.product_has_360_digits
#print axioms Erdos936.EvenForcedChain.even_powerful_lower_bound
