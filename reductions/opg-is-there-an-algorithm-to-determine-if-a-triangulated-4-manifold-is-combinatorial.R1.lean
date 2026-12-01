import OMAStatements.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial

-- Reduction opg-is-there-an-algorithm-to-determine-if-a-triangulated-4-manifold-is-combinatorial.R1 of Is there an algorithm to determine if a triangulated 4-manifold is combinatorially equivalent to the 4-sphere?
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1

open OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial

/-- Finite Pachner paths and relabelings give a semidecision procedure for equivalence. -/
def H1 : Prop :=
  REPred (fun L : List (List ℕ) => CombEquiv 4 (decode L) (sphere 4))

/-- A semidecision procedure for valid closed combinatorial 4-manifolds outside the sphere class. -/
def H2 : Prop :=
  REPred (fun L : List (List ℕ) =>
    IsComb4Manifold (decode L) ∧ ¬ CombEquiv 4 (decode L) (sphere 4))

/-- Input validation includes checking that each vertex link is a combinatorial 3-sphere. -/
def H3 : Prop :=
  ComputablePred (fun L : List (List ℕ) => IsComb4Manifold (decode L))

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial.main := by
  intro hpos hneg hvalid
  unfold H1 REPred at hpos
  unfold H2 REPred at hneg
  obtain ⟨valid, hvalidComp, hvalidEq⟩ := ComputablePred.computable_iff.mp hvalid
  have hvalid_iff (L : List (List ℕ)) : IsComb4Manifold (decode L) ↔ valid L = true :=
    Iff.of_eq (congrFun hvalidEq L)
  let spherical (L : List (List ℕ)) : Prop :=
    IsComb4Manifold (decode L) ∧ CombEquiv 4 (decode L) (sphere 4)
  have hpos' : REPred spherical := by
    refine (Partrec.cond hvalidComp hpos Partrec.none).dom_re.of_eq ?_
    intro L
    cases h : valid L <;> simp [h, spherical, hvalid_iff, Part.assert, Part.some_dom, Part.not_none_dom]
  have always : Partrec (fun _ : List (List ℕ) => Part.some ()) := (Computable.const ()).partrec
  have hneg' : REPred (fun L => ¬ spherical L) := by
    refine (Partrec.cond hvalidComp hneg always).dom_re.of_eq ?_
    intro L
    cases h : valid L <;> simp [h, spherical, hvalid_iff, Part.assert, Part.some_dom]
  have hcomp : ComputablePred spherical :=
    ComputablePred.computable_iff_re_compl_re'.2 ⟨hpos', hneg'⟩
  obtain ⟨f, hf, heq⟩ := ComputablePred.computable_iff.mp hcomp
  refine ⟨f, hf, fun L hL => ?_⟩
  have h := Iff.of_eq (congrFun heq L)
  simpa [spherical, hL] using h.symm

end OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1
