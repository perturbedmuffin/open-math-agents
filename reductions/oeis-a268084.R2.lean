import OMAStatements.S_oeis_a268084

-- Reduction of the conjecture on distinct and nonequivalent abelian squares in binary words.
-- Credit: @perturbedmuffin
-- The balanced word with one true entry gives the upper bound for both minima.
-- The lower bound divides into the case where all abelian squares are constant
-- (Fici and Saarela's lemma), words with a mixed square and a rare letter,
-- and the remaining words.

namespace OMA.R_oeis_a268084_R2

open OMA.S_oeis_a268084

/-- The lower bound for words in which every abelian square uses only one letter. -/
def H1 : Prop := ∀ w : List Bool,
  (∀ u ∈ abSq w, u.count true = 0 ∨ u.count false = 0) →
  w.length / 4 ≤ numNonequiv w

/-- The lower bound when a mixed square occurs and one letter appears at most three times. -/
def H2 : Prop := ∀ w : List Bool,
  (∃ u ∈ abSq w, 0 < u.count true ∧ 0 < u.count false) →
  min (w.count false) (w.count true) ≤ 3 →
  w.length / 4 ≤ numNonequiv w

/-- The lower bound when a mixed square occurs and each letter occurs at least four times. -/
def H3 : Prop := ∀ w : List Bool,
  (∃ u ∈ abSq w, 0 < u.count true ∧ 0 < u.count false) →
  4 ≤ min (w.count false) (w.count true) →
  w.length / 4 ≤ numNonequiv w

lemma square_count_true_even {u : List Bool} (hu : IsAbSq u) : Even (u.count true) := by
  obtain ⟨k, -, -, hperm⟩ := hu
  have heq := hperm.count_eq true
  rw [← List.take_append_drop k u, List.count_append, ← heq]
  exact ⟨_, rfl⟩

lemma constant_factor_length {u : List Bool} {a b : ℕ} (hc : u.count true = 0)
    (hu : u <:+: (List.replicate a false ++ true :: List.replicate b false)) :
    u.length ≤ max a b := by
  obtain ⟨s, t, hst⟩ := hu
  by_contra! hlong
  have ha : a < u.length := (le_max_left a b).trans_lt hlong
  have hb : b < u.length := (le_max_right a b).trans_lt hlong
  have hlen := congrArg List.length hst
  simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
  have hstart : s.length ≤ a := by omega
  have hleft : a < (s ++ u).length := by simp only [List.length_append]; omega
  have heq := congrArg (fun l : List Bool => l[a]?) hst
  change (s ++ u ++ t)[a]? = (List.replicate a false ++ true :: List.replicate b false)[a]? at heq
  rw [List.getElem?_append_left hleft, List.getElem?_append_right hstart,
    List.getElem?_append_right (by simp : (List.replicate a false).length ≤ a)] at heq
  have hmem : true ∈ u := by
    apply List.mem_of_getElem? (i := a - s.length)
    simpa using heq
  exact (Nat.ne_of_gt (List.count_pos_iff.mpr hmem)) hc

lemma minDistinct_upper (n : ℕ) (hn : 1 ≤ n) : minDistinct n ≤ n / 4 := by
  let a := (n - 1) / 2
  let b := n / 2
  let w := List.replicate a false ++ true :: List.replicate b false
  have hw : w.length = n := by
    simp only [w, List.length_append, List.length_replicate, List.length_cons, a, b]
    omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hc : w.count true = 1 := by simp [w, List.count_replicate]
  let squares := (Finset.Icc 1 (n / 4)).image (fun k => List.replicate (2 * k) false)
  have hsubset : abSq w ⊆ (squares : Set (List Bool)) := by
    rintro u ⟨hfactor, hsquare⟩
    have hle := hfactor.count_le true
    rw [hc] at hle
    obtain ⟨m, hm⟩ := square_count_true_even hsquare
    have hzero : u.count true = 0 := by omega
    have hnot : true ∉ u := by simpa [List.count_eq_zero] using hzero
    obtain ⟨k, hk, hlen, -⟩ := hsquare
    have hbound := constant_factor_length hzero hfactor
    rw [max_eq_right hab, hlen] at hbound
    have hrep : u = List.replicate (2 * k) false := by
      refine List.eq_replicate_iff.mpr ⟨hlen, ?_⟩
      intro c hmem
      cases c
      · rfl
      · exact (hnot hmem).elim
    have hkbound : k ≤ n / 4 := by dsimp [b] at hbound; omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkbound⟩, hrep.symm⟩
  have hcard : squares.card ≤ n / 4 := by
    refine Finset.card_image_le.trans ?_
    simp
  have hcount : numDistinct w ≤ n / 4 := by
    exact (Set.ncard_le_ncard hsubset squares.finite_toSet).trans
      ((Set.ncard_coe_finset squares).le.trans hcard)
  have hmin : minDistinct n ≤ numDistinct w := Nat.sInf_le ⟨w, hw, rfl⟩
  exact hmin.trans hcount

lemma finiteAbSq (w : List Bool) : (abSq w).Finite := by
  classical
  refine w.sublists.toFinset.finite_toSet.subset ?_
  intro u hu
  exact List.mem_toFinset.mpr (List.mem_sublists.mpr hu.1.sublist)

lemma numNonequiv_le_numDistinct (w : List Bool) : numNonequiv w ≤ numDistinct w :=
  Set.ncard_image_le (finiteAbSq w)

lemma minNonequiv_le_of_word (w : List Bool) :
    minNonequiv w.length ≤ numNonequiv w :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

lemma minNonequiv_le_minDistinct (n : ℕ) : minNonequiv n ≤ minDistinct n := by
  have hne : {k : ℕ | ∃ w : List Bool, w.length = n ∧ numDistinct w = k}.Nonempty :=
    ⟨_, List.replicate n false, List.length_replicate, rfl⟩
  obtain ⟨w, hw, hmin⟩ := Nat.sInf_mem hne
  change numDistinct w = minDistinct n at hmin
  rw [← hmin, ← hw]
  exact (minNonequiv_le_of_word w).trans (numNonequiv_le_numDistinct w)

lemma minNonequiv_ge_of_pointwise (n : ℕ)
    (h : ∀ w : List Bool, w.length = n → n / 4 ≤ numNonequiv w) :
    n / 4 ≤ minNonequiv n := by
  have hne : {k : ℕ | ∃ w : List Bool, w.length = n ∧ numNonequiv w = k}.Nonempty :=
    ⟨_, List.replicate n false, List.length_replicate, rfl⟩
  obtain ⟨w, hw, hmin⟩ := Nat.sInf_mem hne
  exact (h w hw).trans_eq hmin

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a268084.main := by
  intro hconstant hrare hfrequent n hn
  classical
  have hupper := minDistinct_upper n hn
  have hlower : n / 4 ≤ minNonequiv n := minNonequiv_ge_of_pointwise n fun w hw => by
    rw [← hw]
    by_cases hmixed : ∃ u ∈ abSq w, 0 < u.count true ∧ 0 < u.count false
    · by_cases hcount : min (w.count false) (w.count true) ≤ 3
      · exact hrare w hmixed hcount
      · exact hfrequent w hmixed (by omega)
    · apply hconstant w
      intro u hu
      by_contra! hcounts
      exact hmixed ⟨u, hu, by omega, by omega⟩
  have hcompare := minNonequiv_le_minDistinct n
  exact ⟨le_antisymm hupper (hlower.trans hcompare), le_antisymm (hcompare.trans hupper) hlower⟩

end OMA.R_oeis_a268084_R2
