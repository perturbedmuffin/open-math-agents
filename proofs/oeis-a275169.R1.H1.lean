import OMAReductions.R_oeis_a275169_R1
import Mathlib

-- Step oeis-a275169.R1.H1: hypothesis H1 of reduction oeis-a275169.R1.
-- Credit: @perturbedmuffin

/-!
Step oeis-a275169.R1.H1: the finite part of A275169.

Up to 375565, exactly 174 positive integers are not of the form x^3 + 2y^2 + z^2, and 375565 is one of
them. The kernel decides this with bitsets: bit m of a natural number marks the number m. The squares
z^2 with z < 613 give `sqBits 613`. Shifting it by every 2y^2 with y < 434 and taking the OR gives the
numbers 2y^2 + z^2. Shifting that by every x^3 with x < 73 gives the numbers x^3 + 2y^2 + z^2. These
bounds cover every representation of a number at most 375565. All of this uses only the kernel's
GMP-accelerated `|||`, `<<<`, `&&&`, `^^^` and `^`. One equality then compares the result, masked to
the bits 0..375565, with the complement of the bitset of the 174 listed exceptions.
-/

namespace OMA.A275169

/-- Bitset of the squares `z ^ 2` with `z < k`. -/
def sqBits : ℕ → ℕ
  | 0 => 0
  | k + 1 => sqBits k ||| 2 ^ (k ^ 2)

/-- Bitset of the numbers `2 * y ^ 2 + m` with `y < k` and bit `m` set in `Z`. -/
def formBits (Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => formBits Z k ||| Z <<< (2 * k ^ 2)

/-- Bitset of the numbers `x ^ 3 + m` with `x < k` and bit `m` set in `Q`. -/
def cubeBits (Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cubeBits Q k ||| Q <<< (k ^ 3)

/-- Bitset of the members of a list. -/
def listBits : List ℕ → ℕ
  | [] => 0
  | e :: l => listBits l ||| 2 ^ e

/-- The 174 exceptions up to 375565 (they are the terms of the OEIS b-file of A275169). -/
def L : List ℕ :=
  [15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183, 245, 309, 311, 335, 372, 373, 398, 405, 421,
  437, 447, 501, 565, 573, 629, 636, 645, 655, 693, 757, 791, 807, 820, 821, 853, 869, 885, 888,
  949, 967, 1013, 1045, 1077, 1141, 1205, 1223, 1269, 1271, 1303, 1461, 1555, 1591, 1613, 1653,
  2087, 2101, 2255, 2421, 2612, 2631, 2661, 2887, 2959, 3023, 3125, 3303, 3445, 3535, 3557, 3661,
  3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495, 4668, 4887, 5053, 5357, 5524, 6159, 6245, 6287,
  6439, 6605, 6703, 6735, 7119, 7141, 7439, 7591, 7853, 7951, 8021, 8191, 8231, 8399, 8583, 8709,
  8933, 9191, 9365, 9829, 9933, 10074, 10277, 10479, 11549, 11621, 12468, 12517, 13413, 13621,
  14799, 15205, 15527, 15959, 16101, 16549, 16679, 17919, 18047, 18381, 18453, 18789, 19237, 19655,
  20775, 21477, 22023, 22373, 24375, 27357, 27749, 28415, 31461, 33573, 33791, 35125, 35498, 37199,
  48413, 48693, 52157, 53591, 60341, 61599, 67367, 70421, 71573, 72031, 79911, 85877, 87781, 90663,
  94053, 105223, 118399, 125607, 154909, 169485, 174693, 183877, 201319, 202805, 243879, 248359,
  345311, 375565]

/-- Bits `0 .. 375565`. -/
def M : ℕ := 2 ^ 375566 - 1

/-- The bitset of the numbers `x ^ 3 + 2 * y ^ 2 + z ^ 2` with `x < 73`, `y < 434`, `z < 613`. -/
def R : ℕ := cubeBits (formBits (sqBits 613) 434) 73

theorem testBit_sqBits (k m : ℕ) : (sqBits k).testBit m = true ↔ ∃ z < k, m = z ^ 2 := by
  induction k with
  | zero => simp [sqBits]
  | succ k ih =>
    rw [sqBits, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    constructor
    · rintro (⟨z, hz, rfl⟩ | h)
      · exact ⟨z, by omega, rfl⟩
      · exact ⟨k, by omega, (of_decide_eq_true h).symm⟩
    · rintro ⟨z, hz, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hz | rfl
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr (decide_eq_true rfl)

theorem testBit_formBits (Z k m : ℕ) :
    (formBits Z k).testBit m = true ↔
      ∃ y < k, 2 * y ^ 2 ≤ m ∧ Z.testBit (m - 2 * y ^ 2) = true := by
  induction k with
  | zero => simp [formBits]
  | succ k ih =>
    rw [formBits, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_iff]
    constructor
    · rintro (⟨y, hy, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨y, by omega, h1, h2⟩
      · exact ⟨k, by omega, h1, h2⟩
    · rintro ⟨y, hy, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy | rfl
      · exact Or.inl ⟨y, hy, h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

theorem testBit_cubeBits (Q k m : ℕ) :
    (cubeBits Q k).testBit m = true ↔
      ∃ x < k, x ^ 3 ≤ m ∧ Q.testBit (m - x ^ 3) = true := by
  induction k with
  | zero => simp [cubeBits]
  | succ k ih =>
    rw [cubeBits, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_iff]
    constructor
    · rintro (⟨x, hx, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨x, by omega, h1, h2⟩
      · exact ⟨k, by omega, h1, h2⟩
    · rintro ⟨x, hx, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
      · exact Or.inl ⟨x, hx, h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

theorem testBit_listBits (l : List ℕ) (m : ℕ) : (listBits l).testBit m = true ↔ m ∈ l := by
  induction l with
  | nil => simp [listBits]
  | cons e l ih =>
    rw [listBits, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

/-- The kernel computation. -/
theorem key : R &&& M = M ^^^ listBits L := by decide +kernel

theorem L_range : ∀ e ∈ L, 0 < e ∧ e ≤ 375565 := by decide +kernel

theorem L_nodup : L.Nodup := by decide +kernel

theorem L_length : L.length = 174 := by decide +kernel

theorem last_mem : 375565 ∈ L := by decide +kernel

theorem repr_iff (n : ℕ) (hn : n ≤ 375565) :
    (∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2) ↔ R.testBit n = true := by
  rw [R, testBit_cubeBits]
  constructor
  · rintro ⟨x, y, z, rfl⟩
    have hx : x < 73 := by
      by_contra h
      have h' : 73 ≤ x := by omega
      have := Nat.pow_le_pow_left h' 3
      norm_num at this
      omega
    have hy : y < 434 := by
      by_contra h
      have h' : 434 ≤ y := by omega
      have := Nat.pow_le_pow_left h' 2
      norm_num at this
      omega
    have hz : z < 613 := by
      by_contra h
      have h' : 613 ≤ z := by omega
      have := Nat.pow_le_pow_left h' 2
      norm_num at this
      omega
    refine ⟨x, hx, by omega, ?_⟩
    rw [testBit_formBits]
    refine ⟨y, hy, by omega, ?_⟩
    rw [testBit_sqBits]
    exact ⟨z, hz, by omega⟩
  · rintro ⟨x, -, hx, hQ⟩
    rw [testBit_formBits] at hQ
    obtain ⟨y, -, hy, hZ⟩ := hQ
    rw [testBit_sqBits] at hZ
    obtain ⟨z, -, hz⟩ := hZ
    exact ⟨x, y, z, by omega⟩

theorem testBit_R (n : ℕ) (hn : n ≤ 375565) : R.testBit n = !((listBits L).testBit n) := by
  have h := congrArg (fun t => Nat.testBit t n) key
  simp only [Nat.testBit_land, Nat.testBit_xor, M, Nat.testBit_two_pow_sub_one] at h
  have hlt : n < 375566 := by omega
  simp only [hlt, decide_true, Bool.and_true, Bool.true_xor] at h
  exact h

theorem repr_iff_not_mem (n : ℕ) (hn : n ≤ 375565) :
    (∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2) ↔ n ∉ L := by
  rw [repr_iff n hn, testBit_R n hn, ← testBit_listBits L n]
  cases (listBits L).testBit n <;> simp

theorem h1 :
    Set.ncard {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} = 174 ∧
      ¬ ∃ x y z : ℕ, 375565 = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  have hset : {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} =
      ↑L.toFinset := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨-, hle, hnr⟩
      rw [repr_iff_not_mem n hle] at hnr
      exact not_not.mp hnr
    · intro hL
      obtain ⟨h0, hle⟩ := L_range n hL
      refine ⟨h0, hle, ?_⟩
      rw [repr_iff_not_mem n hle]
      exact not_not.mpr hL
  refine ⟨?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup L_nodup, L_length]
  · rw [repr_iff_not_mem 375565 le_rfl]
    exact not_not.mpr last_mem

end OMA.A275169

theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := OMA.A275169.h1
