import OMAStatements.S_oeis_a262350

-- Reduction oeis-a262350.R1 of A262350: a(1) = 2. For n>1, let s denote the binary string of a(n-1) with the leftmost 1 and following consecutive 0's removed. Then a(n) i
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is a conjunction of two very different claims: that the greedy rule never gets stuck
-- (so a sequence satisfying it exists at all), and that it nevertheless misses infinitely many
-- primes.  The OEIS entry marks the first as proved and the second as the conjecture.
--
-- `main` carries out the construction, which is the work here.  `stp n` carries the pair
-- (last term, list of all terms so far), so the recursion is structural in n and no well-founded
-- machinery is needed; `aa n = (stp (n-1)).1` is the sequence.  `stp_snd` identifies the stored
-- list with `[aa 1, …, aa (n+1)]`, which turns "not yet present" (`∉ (stp n).2`) into the
-- statement's "∀ i, 1 ≤ i → i < n → aa i ≠ p", and then `Nat.sInf_mem` and `Nat.sInf_le` give
-- `IsLeast` at every index from the single fact that the candidate set is nonempty.
--
-- That nonemptiness is H1: a binary string is a prefix of infinitely many primes.  For the empty
-- string (`h = 0`, which is what `tail` returns at a power of two) `BeginsWith 0 p` holds for
-- every p, and for `h ≥ 1` it asks for primes in [h·2^t, (h+1)·2^t) for infinitely many t -- an
-- interval of fixed relative width 1/h, so it follows from the prime number theorem but not from
-- the Bertrand-type bounds available in Mathlib.  Only finitely many primes are ever used before
-- step n, so an infinite supply is exactly what keeps the greedy choice defined.
--
-- H2 is the conjecture itself, which is untouched: the terms are chosen greedily by size inside
-- each residue structure, and nothing is known that forces a prime to be skipped forever.

namespace OMA.R_oeis_a262350_R1

open OMA.S_oeis_a262350

/-- `stp n = (a (n+1), [a 1, …, a (n+1)])`: the greedy construction, structural in `n`. -/
private noncomputable def stp : ℕ → ℕ × List ℕ
  | 0 => (2, [2])
  | n + 1 =>
    (sInf {q : ℕ | q.Prime ∧ q ∉ (stp n).2 ∧ BeginsWith (tail (stp n).1) q},
      (stp n).2 ++ [sInf {q : ℕ | q.Prime ∧ q ∉ (stp n).2 ∧ BeginsWith (tail (stp n).1) q}])

/-- The constructed sequence, indexed from 1. -/
private noncomputable def aa (n : ℕ) : ℕ := (stp (n - 1)).1

private lemma aa_one : aa 1 = 2 := rfl

private lemma stp_snd : ∀ n : ℕ, (stp n).2 = (List.range (n + 1)).map (fun i => aa (i + 1)) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (stp (k + 1)).2 = (stp k).2 ++ [(stp (k + 1)).1] := rfl
    rw [h1, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

private lemma mem_stp {n q : ℕ} : q ∈ (stp n).2 ↔ ∃ i, 1 ≤ i ∧ i < n + 2 ∧ aa i = q := by
  rw [stp_snd]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hi1]⟩

private lemma aa_isLeast (h1 : ∀ h : ℕ, {p : ℕ | p.Prime ∧ BeginsWith h p}.Infinite) :
    ∀ n, 2 ≤ n →
      IsLeast {p : ℕ | p.Prime ∧ (∀ i, 1 ≤ i → i < n → aa i ≠ p) ∧
        BeginsWith (tail (aa (n - 1))) p} (aa n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hidx : m + 2 - 1 = m + 1 := rfl
  rw [hidx]
  set S : Set ℕ := {p : ℕ | p.Prime ∧ (∀ i, 1 ≤ i → i < m + 2 → aa i ≠ p) ∧
      BeginsWith (tail (aa (m + 1))) p} with hS
  have hval : aa (m + 2) =
      sInf {q : ℕ | q.Prime ∧ q ∉ (stp m).2 ∧ BeginsWith (tail (stp m).1) q} := rfl
  have hset : {q : ℕ | q.Prime ∧ q ∉ (stp m).2 ∧ BeginsWith (tail (stp m).1) q} = S := by
    ext q
    simp only [hS, Set.mem_ofPred_eq, mem_stp]
    constructor
    · rintro ⟨hp, hnot, hb⟩
      exact ⟨hp, fun i hi1 hi2 he => hnot ⟨i, hi1, hi2, he⟩, hb⟩
    · rintro ⟨hp, hall, hb⟩
      exact ⟨hp, fun hmem => hall hmem.choose hmem.choose_spec.1 hmem.choose_spec.2.1
        hmem.choose_spec.2.2, hb⟩
  have hfin : {p : ℕ | ∃ i, 1 ≤ i ∧ i < m + 2 ∧ aa i = p}.Finite := by
    have he : {p : ℕ | ∃ i, 1 ≤ i ∧ i < m + 2 ∧ aa i = p} = aa '' (Set.Ico 1 (m + 2)) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ico]
      constructor
      · rintro ⟨i, hi1, hi2, rfl⟩; exact ⟨i, ⟨hi1, hi2⟩, rfl⟩
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨i, hi1, hi2, rfl⟩
    rw [he]
    exact (Set.finite_Ico _ _).image _
  have hne : S.Nonempty := by
    obtain ⟨p, hp⟩ := ((h1 (tail (aa (m + 1)))).sdiff hfin).nonempty
    refine ⟨p, hp.1.1, ?_, hp.1.2⟩
    intro i hi1 hi2 he
    exact hp.2 ⟨i, hi1, hi2, he⟩
  constructor
  · rw [hval, hset]; exact Nat.sInf_mem hne
  · intro b hb
    rw [hval, hset]
    exact Nat.sInf_le hb

def H1 : Prop := ∀ h : ℕ, {p : ℕ | p.Prime ∧ BeginsWith h p}.Infinite

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA262350 a → Set.Infinite {p : ℕ | p.Prime ∧ ∀ n, 1 ≤ n → a n ≠ p}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262350.main := fun h1 h2 =>
  ⟨⟨aa, aa_one, aa_isLeast h1⟩, h2⟩

end OMA.R_oeis_a262350_R1
