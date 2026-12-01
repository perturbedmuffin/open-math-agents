import OMAStatements.S_opg_domination_in_cubic_graphs

-- Cheng, Shen and Zhang prove the girth-at-least-six bound in arXiv:2611.30512, Theorem 1.5.
-- The remaining cases are the three possible shorter girths.
-- Credit: @perturbedmuffin

namespace OMA.R_opg_domination_in_cubic_graphs_R3

open OMA.S_opg_domination_in_cubic_graphs

/-- The published one-third bound for cubic graphs of girth at least six. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → 6 ≤ G.egirth →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ Fintype.card V / 3

/-- The bound for 3-connected cubic graphs with a triangle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → G.egirth = 3 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- The bound for 3-connected triangle-free cubic graphs with a 4-cycle. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → G.egirth = 4 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- The bound for 3-connected cubic graphs of girth five. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → G.egirth = 5 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_domination_in_cubic_graphs.main := by
  intro high triangles squares pentagons V _ _ G _ hregular hconnected
  by_cases hgirth : 6 ≤ G.egirth
  · obtain ⟨D, hdom, hsize⟩ := high V G hregular hgirth
    exact ⟨D, hdom, le_trans hsize (Nat.div_le_div_right (by omega))⟩
  · have hcyclic : ¬ G.IsAcyclic := by
      intro hac
      exact hgirth (by rw [hac.egirth_eq_top]; exact le_top)
    obtain ⟨v, w, hcycle, hlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr hcyclic
    have hshort : w.length < 6 := by
      have hcast : (w.length : ℕ∞) < 6 := by rw [← hlen]; exact lt_of_not_ge hgirth
      exact_mod_cast hcast
    have hlong : 3 ≤ w.length := hcycle.three_le_length
    rcases (by omega : w.length = 3 ∨ w.length = 4 ∨ w.length = 5) with h | h | h
    · exact triangles V G hregular hconnected (by simpa [h] using hlen)
    · exact squares V G hregular hconnected (by simpa [h] using hlen)
    · exact pentagons V G hregular hconnected (by simpa [h] using hlen)

end OMA.R_opg_domination_in_cubic_graphs_R3
