import OMAStatements.S_oeis_a329449

-- Reduction oeis-a329449.R1 of A329449: exactly four primes among the pairwise sums of any four consecutive terms.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for OEIS A329449

The target asserts that the lexicographically earliest sequence `a` of distinct nonnegative
integers whose every four consecutive terms have exactly four prime pairwise sums is a bijection
`ℕ → ℕ`.  Because the terms are defined as `sInf` of a set of extendable continuations, the
statement silently also asserts *existence*: if no valid infinite sequence existed, every term
would be the junk value `sInf ∅ = 0`.

This reduction isolates the two genuinely open inputs:

* `H1` — a valid infinite sequence exists at all (`Extendable []`);
* `H2` — every nonnegative integer eventually enters one of the prefixes `terms k`
  (M. F. Hasler's conjecture, in the form "the greedy search never shuts `v` out forever").

`main` supplies everything else.  From `H1` it propagates extendability along the whole
construction (at each stage the witnessing sequence's own next value belongs to the set whose
infimum is taken, so the set is nonempty and `Nat.sInf_mem` applies), which makes every term a
genuine value of some valid sequence; injectivity of `a` then follows from injectivity of the
witnesses, using that `terms k` is a prefix of `terms m` for `k ≤ m` so that `a` agrees with one
single witness on any finite range of indices.  From `H2` it converts prefix membership into an
index `n` with `a n = v`, giving surjectivity.
-/

namespace OMA.R_oeis_a329449_R1

open OMA.S_oeis_a329449

private lemma terms_length : ∀ k, (terms k).length = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_prefix : ∀ {k m : ℕ}, k ≤ m → terms k <+: terms m := by
  intro k m h
  induction m with
  | zero => simp [Nat.le_zero.1 h]
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · exact (ih (Nat.lt_succ_iff.1 hk)).trans (by simp [terms])
    · have hkm : k = m + 1 := le_antisymm h hk
      subst hkm
      exact List.prefix_rfl

private lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length) :
    l₂.getD n 0 = l₁.getD n 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hn]

/-- Extendability propagates along the construction: the witnessing sequence's own next value is
a legal continuation, so the set whose infimum defines the next term is nonempty. -/
private lemma extendable_terms (h1 : Extendable []) : ∀ k, Extendable (terms k) := by
  intro k
  induction k with
  | zero => exact h1
  | succ k ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have hmem : f k ∈ {m : ℕ | Extendable (terms k ++ [m])} := by
      refine ⟨f, hf, ?_⟩
      intro i hi
      rw [List.length_append, terms_length] at hi
      simp only [List.length_singleton] at hi
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hik)]
        exact hfa i (by rw [terms_length]; exact hik)
      · have hik' : i = k := by omega
        subst hik'
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [terms_length]), terms_length]
        simp
    exact Nat.sInf_mem ⟨f k, hmem⟩

private lemma a_eq {n k : ℕ} (hn : n < k) : (terms k).getD n 0 = a n := by
  rw [a]
  exact getD_of_prefix (terms_prefix hn) (by rw [terms_length]; omega)

private lemma a_injective (h1 : Extendable []) : Function.Injective a := by
  intro n m hnm
  by_contra hne
  wlog hlt : n < m generalizing n m
  · exact this hnm.symm (Ne.symm hne) (by omega)
  obtain ⟨f, hf, hfa⟩ := extendable_terms h1 (m + 1)
  have hn : a n = f n := by
    rw [← a_eq (show n < m + 1 by omega), hfa n (by rw [terms_length]; omega)]
  have hm : a m = f m := by
    rw [← a_eq (show m < m + 1 by omega), hfa m (by rw [terms_length]; omega)]
  exact hne (hf.1 (by rw [← hn, ← hm, hnm]))

private lemma a_surjective (h2 : ∀ v : ℕ, ∃ k, v ∈ terms k) : Function.Surjective a := by
  intro v
  obtain ⟨k, hk⟩ := h2 v
  obtain ⟨n, hn, hv⟩ := List.mem_iff_getElem.1 hk
  refine ⟨n, ?_⟩
  rw [← a_eq (show n < k by rw [← terms_length k]; exact hn), List.getD_eq_getElem _ _ hn, hv]

/-- Some infinite sequence of distinct nonnegative integers has exactly four prime pairwise sums
in every window of four consecutive terms. -/
def H1 : Prop := Extendable []

/-- Every nonnegative integer eventually occurs in one of the greedy prefixes. -/
def H2 : Prop := ∀ v : ℕ, ∃ k, v ∈ terms k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329449.main := fun h1 h2 =>
  ⟨a_injective h1, a_surjective h2⟩

end OMA.R_oeis_a329449_R1
