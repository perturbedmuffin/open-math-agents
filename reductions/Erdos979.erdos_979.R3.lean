import FormalConjectures.ErdosProblems.«979»

/-!
# Erdős Problem 979: additive-energy / collision-counting reduction

Splits `Erdos979.erdos_979` into three logically equivalent additive-energy statements separating
the known exponents `k = 2` (Erdős 1937) and `k = 3` (Erdős) from the open range `k ≥ 4`:

* `H1` (`k = 2` additive energy): for all `M, N`, there exists a nonempty finite set `T` of
  2-element prime multisets with square-sum `≥ N` whose collision energy
  `|{(P, Q) ∈ T × T | ∑ p^2 = ∑ q^2}|` is at least `M * |T|`.
* `H2` (`k = 3` additive energy): the corresponding statement for sums of 3 prime cubes.
* `H3` (`k ≥ 4` additive energy): the corresponding statement for all `k ≥ 4` (equivalent open
  core).

`main` proves the discrete second-moment / additive-energy pigeonhole bridge directly: grouping
`T` by its `k`-th power sum `n`, the collision energy equals `∑ n, (fiber n).card ^ 2`, which
forces a fiber of size at least `M` at some `n ≥ N`, and therefore `Filter.limsup = ⊤` in `ENat`.
-/

-- Reduction Erdos979.erdos_979.R3 of Erdős Problem 979
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos979_erdos_979_R3

/-- Additive-energy formulation for `k = 2` (Erdős 1937): arbitrarily high collision density
among representations as sums of two prime squares above any threshold `N`. -/
def H1 : Prop :=
  ∀ M N : ℕ, ∃ T : Finset (Multiset ℕ), T.Nonempty ∧
    (∀ P ∈ T, P.card = 2 ∧ (∀ p ∈ P, Nat.Prime p) ∧ N ≤ (P.map (. ^ 2)).sum) ∧
    M * T.card ≤ ((T ×ˢ T).filter fun pq =>
      (pq.1.map (. ^ 2)).sum = (pq.2.map (. ^ 2)).sum).card

/-- Additive-energy formulation for `k = 3` (Erdős): arbitrarily high collision density among
representations as sums of three prime cubes above any threshold `N`. -/
def H2 : Prop :=
  ∀ M N : ℕ, ∃ T : Finset (Multiset ℕ), T.Nonempty ∧
    (∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, Nat.Prime p) ∧ N ≤ (P.map (. ^ 3)).sum) ∧
    M * T.card ≤ ((T ×ˢ T).filter fun pq =>
      (pq.1.map (. ^ 3)).sum = (pq.2.map (. ^ 3)).sum).card

/-- Additive-energy formulation for `k ≥ 4` (open core, logically equivalent to `k ≥ 4` of
Erdős Problem 979). -/
def H3 : Prop :=
  ∀ k ≥ 4, ∀ M N : ℕ, ∃ T : Finset (Multiset ℕ), T.Nonempty ∧
    (∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, Nat.Prime p) ∧ N ≤ (P.map (. ^ k)).sum) ∧
    M * T.card ≤ ((T ×ˢ T).filter fun pq =>
      (pq.1.map (. ^ k)).sum = (pq.2.map (. ^ k)).sum).card

lemma exists_large_fiber_of_energy (k M N : ℕ) (T : Finset (Multiset ℕ)) (hT : T.Nonempty)
    (hmem : ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, Nat.Prime p) ∧ N ≤ (P.map (. ^ k)).sum)
    (henergy : M * T.card ≤ ((T ×ˢ T).filter fun pq =>
      (pq.1.map (. ^ k)).sum = (pq.2.map (. ^ k)).sum).card) :
    ∃ n ≥ N, (M : ENat) ≤ (Erdos979.solutionSet n k).encard := by
  let f : Multiset ℕ → ℕ := fun P => (P.map (. ^ k)).sum
  let S : Finset ℕ := T.image f
  have henergy_eq : ((T ×ˢ T).filter fun pq => f pq.1 = f pq.2).card =
      ∑ n ∈ S, (T.filter fun P => f P = n).card ^ 2 := by
    have hprod : ((T ×ˢ T).filter fun pq => f pq.1 = f pq.2).card =
        ∑ P ∈ T, (T.filter fun Q => f P = f Q).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.card_filter]
    rw [hprod]
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S)
      (fun P hP => Finset.mem_image_of_mem f hP)
      (fun P => (T.filter fun Q => f P = f Q).card)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hconst : ∀ P ∈ T.filter (fun P => f P = n),
        (T.filter fun Q => f P = f Q).card = (T.filter fun Q => f Q = n).card := by
      intro P hP
      have hfP : f P = n := (Finset.mem_filter.mp hP).2
      congr 1
      ext Q
      simp [hfP, eq_comm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sq]
  have hcard_eq : T.card = ∑ n ∈ S, (T.filter fun P => f P = n).card :=
    Finset.card_eq_sum_card_image f T
  have hex_fiber : ∃ n ∈ S, M ≤ (T.filter fun P => f P = n).card := by
    by_contra hall
    push_neg at hall
    rcases hT with ⟨P₀, hP₀⟩
    have hn₀ : f P₀ ∈ S := Finset.mem_image_of_mem f hP₀
    have hc₀_pos : 0 < (T.filter fun P => f P = f P₀).card :=
      Finset.card_pos.mpr ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, rfl⟩⟩
    have hlt_n₀ : (T.filter fun P => f P = f P₀).card ^ 2 <
        M * (T.filter fun P => f P = f P₀).card := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (hall (f P₀) hn₀) hc₀_pos
    have hle_all : ∀ n ∈ S, (T.filter fun P => f P = n).card ^ 2 ≤
        M * (T.filter fun P => f P = n).card := by
      intro n hn
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt (hall n hn))
    have hsum_lt : ∑ n ∈ S, (T.filter fun P => f P = n).card ^ 2 <
        ∑ n ∈ S, M * (T.filter fun P => f P = n).card :=
      Finset.sum_lt_sum hle_all ⟨f P₀, hn₀, hlt_n₀⟩
    rw [← Finset.mul_sum, ← hcard_eq] at hsum_lt
    rw [henergy_eq] at henergy
    omega
  rcases hex_fiber with ⟨n, hnS, hMle⟩
  rcases Finset.mem_image.mp hnS with ⟨P₀, hP₀, rfl⟩
  refine ⟨f P₀, (hmem P₀ hP₀).2.2, ?_⟩
  let F : Finset (Multiset ℕ) := T.filter fun P => f P = f P₀
  have hsub : (F : Set (Multiset ℕ)) ⊆ Erdos979.solutionSet (f P₀) k := by
    intro P hP
    have hPm := Finset.mem_filter.mp (Finset.mem_coe.mp hP)
    have hinfo := hmem P hPm.1
    exact ⟨hinfo.1, hinfo.2.1, hPm.2.symm⟩
  calc
    (M : ENat) ≤ (F.card : ENat) := Nat.cast_le.mpr hMle
    _ = (F : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
    _ ≤ (Erdos979.solutionSet (f P₀) k).encard := Set.encard_le_encard hsub

lemma limsup_eq_top_of_frequently_ge (g : ℕ → ENat)
    (h : ∀ M N : ℕ, ∃ n ≥ N, (M : ENat) ≤ g n) :
    Filter.limsup g Filter.atTop = ⊤ := by
  have hall : ∀ M : ℕ, (M : ENat) ≤ Filter.limsup g Filter.atTop := by
    intro M
    refine Filter.le_limsup_of_frequently_le' ?_
    exact Filter.frequently_atTop.mpr fun N => h M N
  cases hx : Filter.limsup g Filter.atTop with
  | top => rfl
  | coe m =>
    have hle : ((m + 1 : ℕ) : ENat) ≤ (m : ENat) := by
      rw [← hx]
      exact hall (m + 1)
    have hnat : m + 1 ≤ m := Nat.cast_le.mp hle
    omega

theorem main : H1 → H2 → H3 → type_of% @Erdos979.erdos_979 := by
  intro h1 h2 h3 k hk
  refine limsup_eq_top_of_frequently_ge (fun n => (Erdos979.solutionSet n k).encard) fun M N => ?_
  by_cases hk2 : k = 2
  · subst hk2
    rcases h1 M N with ⟨T, hT, hmem, henergy⟩
    exact exists_large_fiber_of_energy 2 M N T hT hmem henergy
  · by_cases hk3 : k = 3
    · subst hk3
      rcases h2 M N with ⟨T, hT, hmem, henergy⟩
      exact exists_large_fiber_of_energy 3 M N T hT hmem henergy
    · have hk4 : k ≥ 4 := by omega
      rcases h3 k hk4 M N with ⟨T, hT, hmem, henergy⟩
      exact exists_large_fiber_of_energy k M N T hT hmem henergy

end OMA.R_Erdos979_erdos_979_R3
