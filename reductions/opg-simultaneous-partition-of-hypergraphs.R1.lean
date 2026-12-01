import OMAStatements.S_opg_simultaneous_partition_of_hypergraphs

/-!
Condition the independent uniform coloring on the vertices of degree greater than
`sqrt(mᵢ)` in either hypergraph. There are fewer than `r * sqrt(mᵢ)` such vertices
from each nonempty family by the degree sum. The first hypothesis concerns only the
colors on their union. Its conditional means are weighted sums over edge traces on
that union: a trace of size `k` with distinct colors contributes
`(r - k)! / r^(r - k)` per edge. The other traces contribute zero.

The second hypothesis is a concentration statement for any fixed core coloring. Two
edge indicators are independent if their parts outside the core are disjoint. At most
`r * mᵢ * sqrt(mᵢ)` ordered pairs can overlap outside the core, including the diagonal
for edges with an uncolored vertex. Chebyshev's inequality and the union bound thus
give errors of order `mᵢ^(3/4)` separately, even when the two sizes are very different.
See Kühn and Osthus, Maximizing several cuts simultaneously, Problem 4, for the
original question and its second-moment approach.
-/

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R1

open OMA.S_opg_simultaneous_partition_of_hypergraphs
open scoped BigOperators

/-- A joint lower bound for the conditional means after coloring high-degree vertices. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : Finset (Finset V)) (S : Finset V),
      (∀ e ∈ A, e.card = r) → (∀ e ∈ B, e.card = r) →
      (∀ v : V, v ∈ S ↔ A.card < (A.filter (fun e => v ∈ e)).card ^ 2 ∨
        B.card < (B.filter (fun e => v ∈ e)).card ^ 2) →
      ∃ fixed : (↥S) → Fin r,
        let choices := Finset.univ.filter (fun c : V → Fin r => ∀ x : ↥S, c x = fixed x)
        (r.factorial : ℝ) * A.card / (r : ℝ) ^ r - g A.card ≤
          (∑ c ∈ choices, (numMeetingAll c A : ℝ)) / choices.card ∧
        (r.factorial : ℝ) * B.card / (r : ℝ) ^ r - g B.card ≤
          (∑ c ∈ choices, (numMeetingAll c B : ℝ)) / choices.card

/-- A simultaneous concentration bound around the conditional means with bounded outside degree. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ h : ℕ → ℝ, h =o[Filter.atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (A B : Finset (Finset V)) (S : Finset V),
      (∀ e ∈ A, e.card = r) → (∀ e ∈ B, e.card = r) →
      (∀ v : V, v ∉ S → (A.filter (fun e => v ∈ e)).card ^ 2 ≤ A.card ∧
        (B.filter (fun e => v ∈ e)).card ^ 2 ≤ B.card) →
      ∀ fixed : (↥S) → Fin r,
        let choices := Finset.univ.filter (fun c : V → Fin r => ∀ x : ↥S, c x = fixed x)
        ∃ c ∈ choices,
          (∑ f ∈ choices, (numMeetingAll f A : ℝ)) / choices.card - h A.card ≤ numMeetingAll c A ∧
          (∑ f ∈ choices, (numMeetingAll f B : ℝ)) / choices.card - h B.card ≤ numMeetingAll c B

theorem main : H1 → H2 → type_of% @OMA.S_opg_simultaneous_partition_of_hypergraphs.main := by
  intro h₁ h₂ r hr
  obtain ⟨g, hg, hgcore⟩ := h₁ r hr
  obtain ⟨h, hh, hhext⟩ := h₂ r hr
  refine ⟨fun m => g m + h m, hg.add hh, ?_⟩
  intro V _ _ A B hA hB
  let S : Finset V := Finset.univ.filter (fun v =>
    A.card < (A.filter (fun e => v ∈ e)).card ^ 2 ∨
    B.card < (B.filter (fun e => v ∈ e)).card ^ 2)
  have hcore (v : V) : v ∈ S ↔ A.card < (A.filter (fun e => v ∈ e)).card ^ 2 ∨
      B.card < (B.filter (fun e => v ∈ e)).card ^ 2 := by
    simp [S]
  have houtside (v : V) (hv : v ∉ S) : (A.filter (fun e => v ∈ e)).card ^ 2 ≤ A.card ∧
      (B.filter (fun e => v ∈ e)).card ^ 2 ≤ B.card := by
    simpa only [hcore, not_or, not_lt] using hv
  obtain ⟨fixed, ha, hb⟩ := hgcore V A B S hA hB hcore
  obtain ⟨c, _, hca, hcb⟩ := hhext V A B S hA hB houtside fixed
  exact ⟨c, by linarith only [ha, hca], by linarith only [hb, hcb]⟩

end OMA.R_opg_simultaneous_partition_of_hypergraphs_R1
