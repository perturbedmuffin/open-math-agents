import OMAStatements.S_oeis_a227249

/-!
The sum of the composites through m is the triangular number minus one and minus the sum of
primes through m. This turns the two remaining problems into equations involving the prime
summatory function. The cube equation accounts for the two exceptional values, while prime
exponents at least five must give squares.
-/

namespace OMA.R_oeis_a227249_R1

open Finset OMA.S_oeis_a227249

/-- The nonsquare solutions to the cube equation have the two exceptional bases. -/
def H1 : Prop :=
  ∀ m a : ℕ, (∑ p ∈ (Icc 2 m).filter Nat.Prime, p) + a ^ 3 = (m + 1) * m / 2 - 1 →
    ¬ IsSquare (a ^ 3) → a = 3 ∨ a = 6 ^ 3

/-- At every prime exponent at least five, a solution to the prime sum equation is a square. -/
def H2 : Prop :=
  ∀ m a p : ℕ, p.Prime → 5 ≤ p →
    (∑ q ∈ (Icc 2 m).filter Nat.Prime, q) + a ^ p = (m + 1) * m / 2 - 1 →
    IsSquare (a ^ p)

lemma composites_infinite : (Set.ofPred fun m : ℕ => 1 < m ∧ ¬ m.Prime).Infinite := by
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => 2 * (n + 2)) (by
    intro a b hab
    change 2 * (a + 2) = 2 * (b + 2) at hab
    omega)).mono ?_
  rintro _ ⟨n, rfl⟩
  change 1 < 2 * (n + 2) ∧ ¬ (2 * (n + 2)).Prime
  refine ⟨by omega, ?_⟩
  intro hp
  have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp (dvd_mul_right 2 (n + 2))
  omega

private lemma composite_strictMono : StrictMono composite := Nat.nth_strictMono composites_infinite

private lemma composite_prefix_eq_filter (k : ℕ) (hk : 1 ≤ k) :
    (range k).map ⟨composite, composite_strictMono.injective⟩ =
      (Icc 2 (composite (k - 1))).filter (fun m => ¬ m.Prime) := by
  ext m
  simp only [mem_map, mem_range, Function.Embedding.coeFn_mk, mem_filter, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hm : 1 < composite i ∧ ¬ (composite i).Prime :=
      Nat.nth_mem_of_infinite composites_infinite i
    exact ⟨⟨hm.1, composite_strictMono.monotone (by omega)⟩, hm.2⟩
  · rintro ⟨⟨hm2, hmax⟩, hnp⟩
    have hm : m ∈ (Set.ofPred fun n : ℕ => 1 < n ∧ ¬ n.Prime) := ⟨hm2, hnp⟩
    obtain ⟨i, hi⟩ := Nat.subset_range_nth hm
    change composite i = m at hi
    have hi_le := composite_strictMono.le_iff_le.mp (hi.trans_le hmax)
    exact ⟨i, by omega, hi⟩

private lemma sum_Icc_two (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Icc 2 m, j = (m + 1) * m / 2 - 1 := by
  have hp : ((range (m + 1)).filter (fun n => 2 ≤ n)) = Icc 2 m := by
    ext n
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  have hq : ((range (m + 1)).filter (fun n => ¬ 2 ≤ n)) = range 2 := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  have h := sum_filter_add_sum_filter_not (range (m + 1)) (fun n => 2 ≤ n) (fun n => n)
  have htwo : ∑ n ∈ range 2, n = 1 := by decide
  rw [hp, hq, htwo, sum_range_id, Nat.add_sub_cancel] at h
  omega

private lemma sum_primes_add_composites (k : ℕ) (hk : 1 ≤ k) :
    let m := composite (k - 1)
    (∑ p ∈ (Icc 2 m).filter Nat.Prime, p) + S k = (m + 1) * m / 2 - 1 := by
  dsimp only
  have hm : 2 ≤ composite (k - 1) := (Nat.nth_mem_of_infinite composites_infinite (k - 1)).1
  have hs : S k = ∑ j ∈ (Icc 2 (composite (k - 1))).filter (fun n => ¬ n.Prime), j := by
    rw [S, ← composite_prefix_eq_filter k hk, sum_map]
    rfl
  rw [hs, sum_filter_add_sum_filter_not, sum_Icc_two _ hm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227249.main := by
  intro hc hh k hk hpower hnonsq
  obtain ⟨a, b, hb, hab⟩ := hpower
  obtain ⟨p, hp, ⟨d, rfl⟩⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  have hroot : (a ^ d) ^ p = S k := by
    rw [← pow_mul, Nat.mul_comm]
    exact hab
  by_cases hp2 : p = 2
  · subst p
    exact (hnonsq ⟨a ^ d, by simpa only [pow_two] using hroot.symm⟩).elim
  have heq := sum_primes_add_composites k hk
  dsimp only at heq
  rw [← hroot] at heq hnonsq
  by_cases hp3 : p = 3
  · subst p
    rcases hc _ _ heq hnonsq with ha | ha
    · exact Or.inl (by rw [← hroot, ha])
    · exact Or.inr (hroot.symm.trans (by rw [ha]; decide))
  · have hodd := hp.eq_two_or_odd.resolve_left hp2
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    exact (hnonsq (hh _ _ p hp hp5 heq)).elim

end OMA.R_oeis_a227249_R1
