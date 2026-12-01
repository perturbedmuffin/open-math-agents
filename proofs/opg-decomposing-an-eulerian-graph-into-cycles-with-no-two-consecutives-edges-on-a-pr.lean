import OMAStatements.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr

-- Problem: Decomposing an eulerian graph into cycles with no two consecutives edges on a prescribed eulerian tour.
-- This is Sabidussi's compatibility conjecture, proved in N. Ulyanov, arXiv:2607.13225 (Theorem 1.1).
-- The proof below is the Lean formalization from https://github.com/gexahedron/sabidussi-lean at commit
-- 58307d74da99ec6e4fe28e012c30c83e369c54c3 (Apache License 2.0), used under that license.
-- Changes made here: its modules Statement, Color, LocalPattern, Parity, OddBalance, CyclicWord,
-- LoopMultigraph and LoopGraphBridge are concatenated into one file, each inside its own section.
-- Two tactic steps are adjusted for Lean 4.33.1: `F2.mul_self` uses `revert a; decide`, and one
-- `simp` in `incidentColor_eq_halfEdgeColor` became `exact congrArg x (T.edge.symm_apply_apply _).symm`.
-- The final section, OMA.SabidussiBridge, is new. It turns the tour of this statement into an
-- endpoint multigraph with an Euler tour. It shows that the formalization's minimal even edge sets
-- are exactly the IsCycle sets here (loopless case), and it reads off the decomposition P.

-- ===== Sabidussi/Statement.lean =====
section

/-!
# Trusted statement layer for Sabidussi compatibility

This module contains only the public data and predicates occurring in the headline theorem. It is
the trusted import boundary for `leanprover/comparator`; proof modules build on it, but it does not
-/

namespace Sabidussi

/-- A finite labelled endpoint multigraph. Parallel edges and loops are allowed. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The endpoint vertex of a half-edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- Half-edges incident with a vertex. A loop contributes both of its numbered ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A nonempty closed Euler tour using every labelled edge exactly once. -/
structure EulerTour (G : LoopMultigraph V E) where
  /-- The edge positions are `Fin (n + 1)`. -/
  n : ℕ
  /-- Every edge object occurs at exactly one position. -/
  edge : Fin (n + 1) ≃ E
  /-- The end from which the edge at a position is traversed. -/
  depart : Fin (n + 1) → Fin 2
  /-- The arrival end at a position is the departure vertex at the next position. -/
  continuous : ∀ i,
    G.endAt (edge i) (Fin.rev (depart i)) =
      G.endAt (edge (finRotate (n + 1) i)) (depart (finRotate (n + 1) i))

namespace EulerTour

variable [DecidableEq V] {G : LoopMultigraph V E} (T : G.EulerTour)

/-- Positions in the cyclic edge word. -/
abbrev Pos := Fin (T.n + 1)

/-- The next edge position. -/
def next (i : T.Pos) : T.Pos := finRotate (T.n + 1) i

/-- The previous edge position. -/
def prev (i : T.Pos) : T.Pos := (finRotate (T.n + 1)).symm i

end EulerTour

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

/-- The ordinary natural-number degree of `v` in an edge set. Edge ends are counted, so this
definition also has the standard behavior for multigraphs. -/
def degreeIn (F : Finset E) (v : V) : ℕ :=
  ((F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ G.endAt h.1 h.2 = v).card

/-- Two labelled edges meet if some numbered end of one has the same endpoint as some numbered
end of the other. An edge meets itself, and parallel edges meet at both endpoints. -/
def EdgeAdjacent (e f : E) : Prop :=
  ∃ i j : Fin 2, G.endAt e i = G.endAt f j

/-- Edge-chain connectivity of a nonempty edge-supported subgraph. -/
def EdgeConnected (F : Finset E) : Prop :=
  ∃ root ∈ F, ∀ e ∈ F,
    Relation.ReflTransGen
      (fun x y : E ↦ x ∈ F ∧ y ∈ F ∧ G.EdgeAdjacent x y) root e

/-- The vertices incident with at least one edge of `F`. -/
def edgeSupport (F : Finset E) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ F, ∃ i : Fin 2, G.endAt e i = v

/-- An ordinary circuit: a nonempty connected edge-supported subgraph in which every supported
vertex has degree two. -/
structure OrdinaryCircuit where
  edges : Finset E
  nonempty : edges.Nonempty
  connected : G.EdgeConnected edges
  twoRegular : ∀ v : V, v ∈ G.edgeSupport edges → G.degreeIn edges v = 2

/-- A partition of all labelled edges into ordinary connected 2-regular circuits. -/
structure OrdinaryCircuitDecomposition where
  circuits : List G.OrdinaryCircuit
  coveredOnce : ∀ e : E, (circuits.filter fun C ↦ e ∈ C.edges).length = 1

/-- Compatibility stated for ordinary circuits. -/
def OrdinaryCircuitDecomposition.Compatible {G : LoopMultigraph V E}
    (S : G.OrdinaryCircuitDecomposition) (T : G.EulerTour) : Prop :=
  ∀ (i : T.Pos) (C : G.OrdinaryCircuit), C ∈ S.circuits →
    ¬ (T.edge (T.prev i) ∈ C.edges ∧ T.edge i ∈ C.edges)

end LoopMultigraph
end Sabidussi

end

-- ===== Sabidussi/Color.lean =====
section

/-!
# The four colours used in the Sabidussi proof

This file contains the elementary algebra over `F₂²` used by the proof. We use an explicit
product so that the three admissible local frames can be given by concrete formulas.
-/

namespace Sabidussi

open scoped BigOperators

/-- The field with two elements. -/
abbrev F₂ := ZMod 2

/-- The four-element colour space. -/
abbrev Color := F₂ × F₂

@[simp]
theorem F₂_add_self (x : F₂) : x + x = 0 := ZModModule.add_self x

@[simp]
theorem color_add_self (x : Color) : x + x = 0 := by
  ext <;> simp

theorem F₂_add_shuffle (a b : F₂) : a + (b + (a + b)) = 0 := by
  calc
    a + (b + (a + b)) = (a + a) + (b + b) := by abel
    _ = 0 := by simp

/-- The alternating form polarizing `quadratic`. -/
def bracket (x y : Color) : F₂ := x.1 * y.2 + x.2 * y.1

/-- The quadratic form detecting the colour `(1, 1)`. -/
def quadratic (x : Color) : F₂ := x.1 * x.2

@[simp]
theorem bracket_apply (x y : Color) : bracket x y = x.1 * y.2 + x.2 * y.1 := rfl

@[simp]
theorem quadratic_apply (x : Color) : quadratic x = x.1 * x.2 := rfl

@[simp]
theorem bracket_zero_left (x : Color) : bracket 0 x = 0 := by
  simp [bracket]

@[simp]
theorem bracket_zero_right (x : Color) : bracket x 0 = 0 := by
  simp [bracket]

theorem bracket_add_left (x y z : Color) :
    bracket (x + y) z = bracket x z + bracket y z := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]
  ring

theorem bracket_add_right (x y z : Color) :
    bracket x (y + z) = bracket x y + bracket x z := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]
  ring

/-- Bracketing with a fixed left argument, as an additive homomorphism. -/
def bracketRightHom (x : Color) : Color →+ F₂ where
  toFun := bracket x
  map_zero' := bracket_zero_right x
  map_add' := bracket_add_right x

@[simp]
theorem bracketRightHom_apply (x y : Color) : bracketRightHom x y = bracket x y := rfl

theorem sum_bracket_right {I : Type*} [Fintype I] (x : Color) (f : I → Color) :
    ∑ i, bracket x (f i) = bracket x (∑ i, f i) := by
  change ∑ i, bracketRightHom x (f i) = bracketRightHom x (∑ i, f i)
  exact (map_sum (bracketRightHom x) f Finset.univ).symm

theorem bracket_comm (x y : Color) : bracket x y = bracket y x := by
  simp [bracket, add_comm, mul_comm]

@[simp]
theorem bracket_self (x : Color) : bracket x x = 0 := by
  simp [bracket, mul_comm]

theorem quadratic_add (x y : Color) :
    quadratic (x + y) = quadratic x + quadratic y + bracket x y := by
  simp only [quadratic, bracket, Prod.fst_add, Prod.snd_add]
  ring

/-- The three locally admissible difference vectors at a 6-valent vertex. -/
def tripleDifference (t : Color) : Fin 3 → Color
  | ⟨0, _⟩ => t
  | ⟨1, _⟩ => (t.2, t.1 + t.2)
  | ⟨2, _⟩ => (t.1 + t.2, t.1)

@[simp]
theorem tripleDifference_zero (t : Color) : tripleDifference t 0 = t := rfl

@[simp]
theorem tripleDifference_one (t : Color) :
    tripleDifference t 1 = (t.2, t.1 + t.2) := rfl

@[simp]
theorem tripleDifference_two (t : Color) :
    tripleDifference t 2 = (t.1 + t.2, t.1) := rfl

theorem sum_tripleDifference (t : Color) : ∑ i, tripleDifference t i = 0 := by
  rw [Fin.sum_univ_three]
  change t + (t.2, t.1 + t.2) + (t.1 + t.2, t.1) = 0
  ext
  · change t.1 + t.2 + (t.1 + t.2) = 0
    exact F₂_add_self (t.1 + t.2)
  · change t.2 + (t.1 + t.2) + t.1 = 0
    calc
      t.2 + (t.1 + t.2) + t.1 = (t.1 + t.1) + (t.2 + t.2) := by abel
      _ = 0 := by simp

theorem tripleDifference_ne_zero (t : Color) (ht : t ≠ 0) (i : Fin 3) :
    tripleDifference t i ≠ 0 := by
  fin_cases i
  · simpa using ht
  · intro h
    apply ht
    rcases Prod.mk_eq_zero.mp h with ⟨h₂, hsum⟩
    ext
    · simpa [h₂] using hsum
    · exact h₂
  · intro h
    apply ht
    rcases Prod.mk_eq_zero.mp h with ⟨hsum, h₁⟩
    ext
    · exact h₁
    · simpa [h₁] using hsum

/-- At a 4-valent vertex the two local differences coincide. -/
def doubleDifference (t : Color) : Fin 2 → Color := fun _ ↦ t

theorem sum_doubleDifference (t : Color) : ∑ i, doubleDifference t i = 0 := by
  rw [Fin.sum_univ_two]
  exact color_add_self t

theorem doubleDifference_ne_zero (t : Color) (ht : t ≠ 0) (i : Fin 2) :
    doubleDifference t i ≠ 0 := by
  simpa [doubleDifference] using ht

/-- The local quadratic contribution from two equal nonzero differences vanishes. -/
theorem double_local_quadratic (t : Color) :
    (∑ i, quadratic (doubleDifference t i)) +
      (∑ i, ∑ j,
        if j < i then bracket (doubleDifference t i) (doubleDifference t j) else 0) = 0 := by
  simp only [Fin.sum_univ_two, doubleDifference, quadratic, bracket]
  norm_num
  ring_nf
  rw [show (2 : F₂) = 0 from ZMod.natCast_self 2]
  simp

/-- The local quadratic contribution from the three `tripleDifference`s vanishes. -/
theorem triple_local_quadratic (t : Color) :
    (∑ i, quadratic (tripleDifference t i)) +
      (∑ i, ∑ j,
        if j < i then bracket (tripleDifference t i) (tripleDifference t j) else 0) = 0 := by
  simp only [Fin.sum_univ_three, tripleDifference, quadratic, bracket]
  split_ifs <;> try omega
  ring_nf
  rw [show (8 : F₂) = 0 from (show Even 8 by exact ⟨4, rfl⟩).natCast_zmod_two,
    show (4 : F₂) = 0 from (show Even 4 by exact ⟨2, rfl⟩).natCast_zmod_two]
  simp

end Sabidussi

end

-- ===== Sabidussi/LocalPattern.lean =====
section

/-!
# Local difference patterns

For every number `n + 2` of transition occurrences we construct three admissible local patterns.
The construction is the degree-splitting step of the manuscript written without changing the
graph: remove pairs of occurrences recursively, ending with a pair or a triple.
-/

namespace Sabidussi

open scoped BigOperators

/-- A fixed enumeration of the three nonzero colours. -/
def choiceColor (c : Fin 3) : Color := tripleDifference (1, 0) c

theorem choiceColor_ne_zero (c : Fin 3) : choiceColor c ≠ 0 := by
  apply tripleDifference_ne_zero
  norm_num [Prod.ext_iff]

theorem sum_choiceColor : ∑ c, choiceColor c = 0 := by
  exact sum_tripleDifference (1, 0)

theorem sum_tripleDifference_choice (i : Fin 3) :
    ∑ c, tripleDifference (choiceColor c) i = 0 := by
  fin_cases i <;>
    simp [Fin.sum_univ_three, choiceColor, tripleDifference, Prod.ext_iff]

/-- Three local patterns on `n + 2` occurrences.  For `2` occurrences the difference is constant;
for `3` it is the anisotropic triple; every additional pair receives the same nonzero colour and
is then removed recursively. -/
def localDifference : (n : ℕ) → Fin 3 → Fin (n + 2) → Color
  | 0, c => doubleDifference (choiceColor c)
  | 1, c => tripleDifference (choiceColor c)
  | n + 2, c =>
      Fin.cases (choiceColor c) (Fin.cases (choiceColor c) (localDifference n c))

@[simp]
theorem localDifference_zero (c : Fin 3) :
    localDifference 0 c = doubleDifference (choiceColor c) := rfl

@[simp]
theorem localDifference_one (c : Fin 3) :
    localDifference 1 c = tripleDifference (choiceColor c) := rfl

theorem localDifference_ne_zero (n : ℕ) (c : Fin 3) (i : Fin (n + 2)) :
    localDifference n c i ≠ 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact doubleDifference_ne_zero _ (choiceColor_ne_zero c) i
  | one => exact tripleDifference_ne_zero _ (choiceColor_ne_zero c) i
  | more n ih _ =>
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ih k) j) i
      · exact choiceColor_ne_zero c
      · exact choiceColor_ne_zero c

theorem sum_localDifference_occurrences (n : ℕ) (c : Fin 3) :
    ∑ i, localDifference n c i = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact sum_doubleDifference (choiceColor c)
  | one => exact sum_tripleDifference (choiceColor c)
  | more n ih _ =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [localDifference, Fin.cases_zero, Fin.cases_succ]
      calc
        choiceColor c + (choiceColor c + ∑ i, localDifference n c i) =
            (choiceColor c + choiceColor c) + ∑ i, localDifference n c i := by abel
        _ = 0 := by rw [color_add_self, zero_add, ih]

theorem sum_localDifference_choices (n : ℕ) (i : Fin (n + 2)) :
    ∑ c, localDifference n c i = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [doubleDifference] using sum_choiceColor
  | one => exact sum_tripleDifference_choice i
  | more n ih _ =>
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ih k) j) i
      · exact sum_choiceColor
      · exact sum_choiceColor

end Sabidussi

end

-- ===== Sabidussi/Parity.lean =====
section

/-!
# Parity algebra for the four-colour argument

This file records the two finite characteristic-two calculations used after the local choices
have been balanced: polarization of the quadratic form along an ordered word, and recovery of
the parity of all four colour classes from its linear and quadratic moments.
-/

namespace Sabidussi

open scoped BigOperators

/-- The sum of the bracket over all ordered pairs of positions, each pair occurring with its
smaller position second. -/
def orderedPairBracket {n : ℕ} (f : Fin n → Color) : F₂ :=
  ∑ i, ∑ j, if j < i then bracket (f i) (f j) else 0

private theorem orderedPairBracket_inner_castSucc {n : ℕ} (f : Fin (n + 1) → Color)
    (i : Fin n) :
    (∑ j : Fin (n + 1),
        if j < i.castSucc then bracket (f i.castSucc) (f j) else 0) =
      ∑ j : Fin n, if j < i then bracket (f i.castSucc) (f j.castSucc) else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hnlt : ¬ Fin.last n < i.castSucc := (Fin.castSucc_lt_last i).asymm
  rw [if_neg hnlt, add_zero]
  simp

private theorem orderedPairBracket_inner_last {n : ℕ} (f : Fin (n + 1) → Color) :
    (∑ j : Fin (n + 1),
        if j < Fin.last n then bracket (f (Fin.last n)) (f j) else 0) =
      ∑ j : Fin n, bracket (f j.castSucc) (f (Fin.last n)) := by
  calc
    _ = ∑ j : Fin n, bracket (f (Fin.last n)) (f j.castSucc) := by
      rw [Fin.sum_univ_castSucc]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact bracket_comm _ _

/-- Adding the last position adds precisely its brackets with all earlier positions. -/
theorem orderedPairBracket_succ {n : ℕ} (f : Fin (n + 1) → Color) :
    orderedPairBracket f =
      orderedPairBracket (fun i : Fin n ↦ f i.castSucc) +
        bracket (∑ i : Fin n, f i.castSucc) (f (Fin.last n)) := by
  unfold orderedPairBracket
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact orderedPairBracket_inner_castSucc f i
  · rw [orderedPairBracket_inner_last]
    let g : Color →+ F₂ :=
      { toFun := fun x ↦ bracket x (f (Fin.last n))
        map_zero' := bracket_zero_left _
        map_add' := fun x y ↦ bracket_add_left x y _ }
    change (∑ i : Fin n, g (f i.castSucc)) = g (∑ i : Fin n, f i.castSucc)
    exact (map_sum g (fun i : Fin n ↦ f i.castSucc) Finset.univ).symm

/-- Polarization of `quadratic` along a finite linearly ordered word. -/
theorem quadratic_sum_fin : ∀ {n : ℕ} (f : Fin n → Color),
    quadratic (∑ i, f i) = (∑ i, quadratic (f i)) + orderedPairBracket f
  | 0, f => by simp [orderedPairBracket, quadratic]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, quadratic_add,
      quadratic_sum_fin (fun i : Fin n ↦ f i.castSucc), orderedPairBracket_succ,
      Fin.sum_univ_castSucc]
    abel

/-- The positions carrying a specified colour. -/
def colorFiber {I : Type*} [Fintype I] [DecidableEq I] (f : I → Color) (c : Color) :
    Finset I :=
  Finset.univ.filter fun i ↦ f i = c

theorem cast_colorFiber_card {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → Color) (c : Color) :
    ((colorFiber f c).card : F₂) = ∑ i, if f i = c then 1 else 0 := by
  symm
  simpa [colorFiber] using
    (Finset.sum_boole (R := F₂) (fun i ↦ f i = c) Finset.univ)

private theorem colorIndicator_eq_product (x c : Color) :
    (if x = c then 1 else 0 : F₂) =
      (1 + x.1 + c.1) * (1 + x.2 + c.2) := by
  rcases x with ⟨a, b⟩
  rcases c with ⟨u, v⟩
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> decide

private theorem colorIndicator_eq_moments (x c : Color) :
    (if x = c then 1 else 0 : F₂) =
      (1 + c.1) * (1 + c.2) + (1 + c.2) * x.1 +
        (1 + c.1) * x.2 + quadratic x := by
  rw [colorIndicator_eq_product]
  simp only [quadratic]
  ring

private def colorFstHom : Color →+ F₂ where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' := fun _ _ ↦ rfl

private def colorSndHom : Color →+ F₂ where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' := fun _ _ ↦ rfl

/-- In an even finite family of four colours, vanishing of the two linear moments and of the
quadratic moment is equivalent to every colour occurring evenly.  This is the forward direction
needed in the Sabidussi argument. -/
theorem colorFiber_card_even_of_moments {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → Color) (hcard : Even (Fintype.card I))
    (hsum : ∑ i, f i = 0) (hquadratic : ∑ i, quadratic (f i) = 0) (c : Color) :
    Even (colorFiber f c).card := by
  have hfst : ∑ i, (f i).1 = 0 := by
    calc
      ∑ i, (f i).1 = colorFstHom (∑ i, f i) := by
        simpa [colorFstHom] using (map_sum colorFstHom f Finset.univ).symm
      _ = 0 := by rw [hsum]; rfl
  have hsnd : ∑ i, (f i).2 = 0 := by
    calc
      ∑ i, (f i).2 = colorSndHom (∑ i, f i) := by
        simpa [colorSndHom] using (map_sum colorSndHom f Finset.univ).symm
      _ = 0 := by rw [hsum]; rfl
  have hcardF₂ : (Fintype.card I : F₂) = 0 :=
    ZMod.natCast_eq_zero_iff_even.mpr hcard
  change ∑ i, (f i).1 * (f i).2 = 0 at hquadratic
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [cast_colorFiber_card]
  simp_rw [colorIndicator_eq_moments]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [hcardF₂, hfst, hsnd, hquadratic]

end Sabidussi

end

-- ===== Sabidussi/OddBalance.lean =====
section

open scoped BigOperators
open Finset

namespace Sabidussi

namespace OddBalance

abbrev F2 := ZMod 2

lemma F2.indicator_zero (a : F2) : (if a = 0 then 1 else 0) = 1 + a := by
  fin_cases a <;> decide

lemma F2.mul_self (a : F2) : a * a = a := by
  revert a
  decide

lemma F2.add_self (a : F2) : a + a = 0 := by
  fin_cases a <;> decide

section

variable {V : Type*} [Fintype V] [DecidableEq V]

def obstruction (b : V → V → Fin 3 → Fin 3 → F2) (x : V → Fin 3) (v : V) : F2 :=
  ∑ u ∈ Finset.univ.erase v, b v u (x v) (x u)

def solutions (b : V → V → Fin 3 → Fin 3 → F2) : Finset (V → Fin 3) :=
  Finset.univ.filter fun x => ∀ v, obstruction b x v = 0

lemma cast_solutions_card (b : V → V → Fin 3 → Fin 3 → F2) :
    ((solutions b).card : F2) =
      ∑ x : V → Fin 3, ∏ v : V, (1 + obstruction b x v) := by
  rw [solutions]
  calc
    ((Finset.univ.filter fun x : V → Fin 3 =>
        ∀ v, obstruction b x v = 0).card : F2) =
        ∑ x : V → Fin 3, if ∀ v, obstruction b x v = 0 then 1 else 0 := by
          simpa using (Finset.sum_boole
            (R := F2) (fun x : V → Fin 3 => ∀ v, obstruction b x v = 0) Finset.univ).symm
    _ = ∑ x : V → Fin 3, ∏ v : V, (1 + obstruction b x v) := by
      apply Fintype.sum_congr
      intro x
      rw [show (if ∀ v, obstruction b x v = 0 then 1 else 0 : F2) =
          ∏ v : V, if obstruction b x v = 0 then 1 else 0 by
            simpa only [Finset.mem_univ, forall_const]
              using (Finset.prod_boole
                (s := Finset.univ) (p := fun v : V => obstruction b x v = 0)).symm]
      congr 1
      funext v
      exact F2.indicator_zero _

lemma prod_one_add_expand (q : V → F2) :
    (∏ v : V, (1 + q v)) =
      ∑ S ∈ Finset.univ.powerset, ∏ v ∈ S, q v := by
  simpa [add_comm] using Finset.prod_add q (fun _ : V => (1 : F2)) Finset.univ

lemma sum_prod_one_add_expand (q : (V → Fin 3) → V → F2) :
    (∑ x : V → Fin 3, ∏ v : V, (1 + q x v)) =
      ∑ S ∈ Finset.univ.powerset, ∑ x : V → Fin 3, ∏ v ∈ S, q x v := by
  simp_rw [prod_one_add_expand]
  exact Finset.sum_comm

lemma prod_sum_expand (S : Finset V) (t : V → Finset V) (a : V → V → F2) :
    (∏ v ∈ S, ∑ u ∈ t v, a v u) =
      ∑ f : (v : {v // v ∈ S}) → {u // u ∈ t v},
        ∏ v : {v // v ∈ S}, a v (f v) := by
  rw [Finset.prod_subtype S (fun _ => Iff.rfl)]
  simp_rw [Finset.sum_subtype (t _) (fun _ => Iff.rfl)]
  exact Fintype.prod_sum (fun v : {v // v ∈ S} =>
    fun u : {u // u ∈ t v} => a v u)

abbrev Choice (S : Finset V) :=
  (v : {v // v ∈ S}) → {u : V // u ≠ v}

def choiceTerm (b : V → V → Fin 3 → Fin 3 → F2) (S : Finset V)
    (f : Choice S) (x : V → Fin 3) : F2 :=
  ∏ v : {v // v ∈ S}, b v (f v) (x v) (x (f v))

lemma obstruction_product_expand
    (b : V → V → Fin 3 → Fin 3 → F2) (S : Finset V) (x : V → Fin 3) :
    (∏ v ∈ S, obstruction b x v) =
      ∑ f : Choice S, choiceTerm b S f x := by
  rw [Finset.prod_subtype S (fun _ => Iff.rfl)]
  have hsum (v : V) :
      (∑ u ∈ Finset.univ.erase v, b v u (x v) (x u)) =
        ∑ u : {u : V // u ≠ v}, b v u (x v) (x u) := by
    exact Finset.sum_subtype (Finset.univ.erase v) (by simp)
      (fun u => b v u (x v) (x u))
  simp_rw [obstruction, hsum]
  exact Fintype.prod_sum (fun v : {v // v ∈ S} =>
    fun u : {u : V // u ≠ v} => b v u (x v) (x u))

def totalChoiceTerm (b : V → V → Fin 3 → Fin 3 → F2)
    (S : Finset V) (f : Choice S) : F2 :=
  ∑ x : V → Fin 3, choiceTerm b S f x

lemma sum_obstruction_product_expand
    (b : V → V → Fin 3 → Fin 3 → F2) (S : Finset V) :
    (∑ x : V → Fin 3, ∏ v ∈ S, obstruction b x v) =
      ∑ f : Choice S, totalChoiceTerm b S f := by
  simp_rw [obstruction_product_expand]
  exact Finset.sum_comm

lemma sum_fun_split_at {A M : Type*} [Fintype A] [AddCommMonoid M]
    (w : V) (F : (V → A) → M) :
    (∑ x : V → A, F x) =
      ∑ a : A, ∑ y : ({v : V // v ≠ w} → A),
        F ((Equiv.funSplitAt w A).symm (a, y)) := by
  calc
    (∑ x : V → A, F x) =
        ∑ p : A × ({v : V // v ≠ w} → A),
          F ((Equiv.funSplitAt w A).symm p) := by
            apply Fintype.sum_equiv (Equiv.funSplitAt w A)
            intro x
            exact congrArg F ((Equiv.funSplitAt w A).symm_apply_apply x).symm
    _ = _ := Fintype.sum_prod_type _

lemma Fintype.prod_eq_mul_mul_prod_compl_pair {M : Type*} [CommMonoid M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (h : a ≠ b) (g : ι → M) :
    (∏ i, g i) = g a * g b * ∏ i ∈ ({a, b} : Finset ι)ᶜ, g i := by
  rw [Fintype.prod_eq_mul_prod_compl a]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (by simpa using h.symm)]
  have hset : ({a} : Finset ι)ᶜ \ {b} = ({a, b} : Finset ι)ᶜ := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_singleton,
      Finset.mem_insert, not_or]
  rw [hset, mul_assoc]

lemma totalChoiceTerm_eq_zero_of_source_leaf
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (f : Choice S) (v₀ : {v // v ∈ S}) (w : V)
    (hw : (v₀ : V) = w) (hnotTarget : ∀ v, (f v : V) ≠ w) :
    totalChoiceTerm b S f = 0 := by
  rw [totalChoiceTerm, sum_fun_split_at w]
  rw [Finset.sum_comm]
  apply Fintype.sum_eq_zero
  intro y
  let x₀ : V → Fin 3 := (Equiv.funSplitAt w (Fin 3)).symm (0, y)
  let C : F2 := ∏ v ∈ ({v₀} : Finset {v // v ∈ S})ᶜ,
    b v (f v) (x₀ v) (x₀ (f v))
  have hfactor (a : Fin 3) :
      choiceTerm b S f ((Equiv.funSplitAt w (Fin 3)).symm (a, y)) =
        b w (f v₀) a (y ⟨f v₀, hnotTarget v₀⟩) * C := by
    rw [choiceTerm, Fintype.prod_eq_mul_prod_compl v₀]
    congr 1
    · simp [Equiv.funSplitAt_symm_apply, hw, hnotTarget]
    · apply Finset.prod_congr rfl
      intro v hv
      have hvne : v ≠ v₀ := by simpa using hv
      have hvw : (v : V) ≠ w := by
        intro h
        apply hvne
        apply Subtype.ext
        simpa [hw] using h
      simp [C, x₀, Equiv.funSplitAt_symm_apply, hvw, hnotTarget]
  simp_rw [hfactor]
  rw [← Finset.sum_mul]
  suffices (∑ a : Fin 3, b w (f v₀) a (y ⟨f v₀, hnotTarget v₀⟩)) = 0 by
    rw [this, zero_mul]
  calc
    (∑ a : Fin 3, b w (f v₀) a (y ⟨f v₀, hnotTarget v₀⟩)) =
        ∑ a : Fin 3, b (f v₀) w (y ⟨f v₀, hnotTarget v₀⟩) a := by
          apply Fintype.sum_congr
          intro a
          exact hsymm _ _ _ _
    _ = 0 := hrow (f v₀) w (y ⟨f v₀, hnotTarget v₀⟩)

lemma totalChoiceTerm_eq_zero_of_target_leaf
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (f : Choice S) (v₀ : {v // v ∈ S}) (w : V)
    (hw : (f v₀ : V) = w) (hnotSource : ∀ v, (v : V) ≠ w)
    (huniqueTarget : ∀ v, (f v : V) = w → v = v₀) :
    totalChoiceTerm b S f = 0 := by
  rw [totalChoiceTerm, sum_fun_split_at w]
  rw [Finset.sum_comm]
  apply Fintype.sum_eq_zero
  intro y
  let x₀ : V → Fin 3 := (Equiv.funSplitAt w (Fin 3)).symm (0, y)
  let C : F2 := ∏ v ∈ ({v₀} : Finset {v // v ∈ S})ᶜ,
    b v (f v) (x₀ v) (x₀ (f v))
  have hfactor (a : Fin 3) :
      choiceTerm b S f ((Equiv.funSplitAt w (Fin 3)).symm (a, y)) =
        b v₀ w (y ⟨v₀, hnotSource v₀⟩) a * C := by
    rw [choiceTerm, Fintype.prod_eq_mul_prod_compl v₀]
    congr 1
    · simp [Equiv.funSplitAt_symm_apply, hw, hnotSource]
    · apply Finset.prod_congr rfl
      intro v hv
      have hvne : v ≠ v₀ := by simpa using hv
      have hfw : (f v : V) ≠ w := by
        intro h
        exact hvne (huniqueTarget v h)
      simp [x₀, Equiv.funSplitAt_symm_apply, hnotSource, hfw]
  simp_rw [hfactor]
  rw [← Finset.sum_mul]
  rw [hrow, zero_mul]

lemma totalChoiceTerm_eq_zero_of_twoCycle
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (f : Choice S) (v₀ v₁ : {v // v ∈ S})
    (hne : v₀ ≠ v₁)
    (hf₀ : (f v₀ : V) = v₁) (hf₁ : (f v₁ : V) = v₀)
    (hu₀ : ∀ v, (f v : V) = v₀ → v = v₁)
    (hu₁ : ∀ v, (f v : V) = v₁ → v = v₀) :
    totalChoiceTerm b S f = 0 := by
  have hvne : (v₀ : V) ≠ v₁ := by
    intro h
    exact hne (Subtype.ext h)
  rw [totalChoiceTerm, sum_fun_split_at (v₁ : V)]
  rw [Finset.sum_comm]
  apply Fintype.sum_eq_zero
  intro y
  let x₀ : V → Fin 3 := (Equiv.funSplitAt (v₁ : V) (Fin 3)).symm (0, y)
  let C : F2 := ∏ v ∈ ({v₀, v₁} : Finset {v // v ∈ S})ᶜ,
    b v (f v) (x₀ v) (x₀ (f v))
  have hfactor (a : Fin 3) :
      choiceTerm b S f ((Equiv.funSplitAt (v₁ : V) (Fin 3)).symm (a, y)) =
        b v₀ v₁ (y ⟨v₀, hvne⟩) a * C := by
    rw [choiceTerm, Fintype.prod_eq_mul_mul_prod_compl_pair v₀ v₁ hne]
    have hfac₀ :
        b v₀ (f v₀)
          ((Equiv.funSplitAt (v₁ : V) (Fin 3)).symm (a, y) v₀)
          ((Equiv.funSplitAt (v₁ : V) (Fin 3)).symm (a, y) (f v₀)) =
          b v₀ v₁ (y ⟨v₀, hvne⟩) a := by
      simp [Equiv.funSplitAt_symm_apply, hf₀, hvne]
    have hfac₁ :
        b v₁ (f v₁)
          ((Equiv.funSplitAt (v₁ : V) (Fin 3)).symm (a, y) v₁)
          ((Equiv.funSplitAt (v₁ : V) (Fin 3)).symm (a, y) (f v₁)) =
          b v₀ v₁ (y ⟨v₀, hvne⟩) a := by
      rw [hsymm]
      simp [Equiv.funSplitAt_symm_apply, hf₁, hvne]
    rw [hfac₀, hfac₁, F2.mul_self]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    have hvpair : v ≠ v₀ ∧ v ≠ v₁ := by simpa using hv
    have hv₀ : v ≠ v₀ := hvpair.1
    have hv₁ : v ≠ v₁ := hvpair.2
    have hvw : (v : V) ≠ v₁ := by
      intro h
      exact hv₁ (Subtype.ext h)
    have hfw : (f v : V) ≠ v₁ := by
      intro h
      exact hv₀ (hu₁ v h)
    simp [x₀, Equiv.funSplitAt_symm_apply, hvw, hfw]
  simp_rw [hfactor]
  rw [← Finset.sum_mul]
  rw [hrow, zero_mul]

def Derangement (S : Finset V) :=
  {σ : Equiv.Perm {v // v ∈ S} // ∀ v, σ v ≠ v}

noncomputable instance Derangement.instFintype (S : Finset V) : Fintype (Derangement S) :=
  Fintype.ofInjective
    (fun d : Derangement S => (d.1 : {v // v ∈ S} → {v // v ∈ S})) <| by
      intro d e h
      apply Subtype.ext
      apply Equiv.ext
      exact congrFun h

def Derangement.choice {S : Finset V} (d : Derangement S) : Choice S :=
  fun v => ⟨d.1 v, by
    intro h
    exact d.2 v (Subtype.ext h)⟩

def Derangement.inv {S : Finset V} (d : Derangement S) : Derangement S :=
  ⟨d.1.symm, fun v h => d.2 v <| by
    calc
      d.1 v = d.1 (d.1.symm v) := congrArg d.1 h.symm
      _ = v := d.1.apply_symm_apply v⟩

lemma Derangement.inv_inv {S : Finset V} (d : Derangement S) : d.inv.inv = d := by
  apply Subtype.ext
  exact d.1.symm_symm

lemma choiceTerm_derangement_inv
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (S : Finset V) (d : Derangement S) (x : V → Fin 3) :
    choiceTerm b S d.inv.choice x = choiceTerm b S d.choice x := by
  rw [choiceTerm, choiceTerm]
  calc
    (∏ v : {v // v ∈ S},
        b v (d.inv.choice v) (x v) (x (d.inv.choice v))) =
        ∏ v : {v // v ∈ S},
          b (d.1.symm v) v (x (d.1.symm v)) (x v) := by
            apply Fintype.prod_congr
            intro v
            exact hsymm _ _ _ _
    _ = ∏ v : {v // v ∈ S}, b v (d.choice v) (x v) (x (d.choice v)) := by
      simpa [Derangement.choice, Derangement.inv] using
        (d.1.symm.prod_comp (fun v : {v // v ∈ S} =>
          b v (d.1 v) (x v) (x (d.1 v))))

lemma totalChoiceTerm_derangement_inv
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (S : Finset V) (d : Derangement S) :
    totalChoiceTerm b S d.inv.choice = totalChoiceTerm b S d.choice := by
  apply Fintype.sum_congr
  intro x
  exact choiceTerm_derangement_inv b hsymm S d x

lemma totalChoiceTerm_eq_zero_of_derangement_inv_eq_self
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (hS : S.Nonempty) (d : Derangement S) (hd : d.inv = d) :
    totalChoiceTerm b S d.choice = 0 := by
  let v₀ : {v // v ∈ S} := ⟨hS.choose, hS.choose_spec⟩
  let v₁ : {v // v ∈ S} := d.1 v₀
  have hne : v₀ ≠ v₁ := (d.2 v₀).symm
  have hsigma : d.1.symm = d.1 := congrArg Subtype.val hd
  have hcycle : d.1 v₁ = v₀ := by
    have h := d.1.symm_apply_apply v₀
    rw [hsigma] at h
    exact h
  apply totalChoiceTerm_eq_zero_of_twoCycle b hsymm hrow S d.choice v₀ v₁ hne
  · rfl
  · exact congrArg Subtype.val hcycle
  · intro v hv
    apply d.1.injective
    calc
      d.1 v = v₀ := Subtype.ext hv
      _ = d.1 v₁ := hcycle.symm
  · intro v hv
    apply d.1.injective
    calc
      d.1 v = v₁ := Subtype.ext hv
      _ = d.1 v₀ := rfl

def CoveredChoice (S : Finset V) :=
  {f : Choice S // ∀ w : {w // w ∈ S}, ∃ v, (f v : V) = w}

noncomputable instance CoveredChoice.instFintype (S : Finset V) :
    Fintype (CoveredChoice S) :=
  Fintype.ofInjective (fun f : CoveredChoice S => f.1) Subtype.val_injective

noncomputable def CoveredChoice.toDerangement {S : Finset V}
    (c : CoveredChoice S) : Derangement S := by
  let r : {w // w ∈ S} → {v // v ∈ S} := fun w => Classical.choose (c.2 w)
  have hr (w : {w // w ∈ S}) : (c.1 (r w) : V) = w :=
    Classical.choose_spec (c.2 w)
  have rinj : Function.Injective r := by
    intro w z h
    apply Subtype.ext
    calc
      (w : V) = c.1 (r w) := (hr w).symm
      _ = c.1 (r z) := by rw [h]
      _ = z := hr z
  have rsurj : Function.Surjective r :=
    (Finite.injective_iff_surjective.mp rinj)
  have hmem (v : {v // v ∈ S}) : (c.1 v : V) ∈ S := by
    obtain ⟨w, rfl⟩ := rsurj v
    rw [hr]
    exact w.2
  let g : {v // v ∈ S} → {v // v ∈ S} := fun v => ⟨c.1 v, hmem v⟩
  have gsurj : Function.Surjective g := by
    intro w
    obtain ⟨v, hv⟩ := c.2 w
    exact ⟨v, Subtype.ext hv⟩
  let σ : Equiv.Perm {v // v ∈ S} :=
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨gsurj, rfl⟩)
  exact ⟨σ, fun v hv => (c.1 v).2 <| by
    have := congrArg Subtype.val hv
    exact this⟩

def Derangement.toCoveredChoice {S : Finset V} (d : Derangement S) : CoveredChoice S :=
  ⟨d.choice, fun w => ⟨d.1.symm w, by
    exact congrArg Subtype.val (d.1.apply_symm_apply w)⟩⟩

lemma CoveredChoice.toDerangement_choice {S : Finset V} (c : CoveredChoice S) :
    c.toDerangement.choice = c.1 := by
  funext v
  apply Subtype.ext
  rfl

lemma Derangement.choice_injective {S : Finset V} :
    Function.Injective (fun d : Derangement S => d.choice) := by
  intro d e h
  apply Subtype.ext
  apply Equiv.ext
  intro v
  apply Subtype.ext
  simpa [Derangement.choice] using congrArg Subtype.val (congrFun h v)

noncomputable def coveredChoiceEquivDerangement (S : Finset V) :
    CoveredChoice S ≃ Derangement S where
  toFun := CoveredChoice.toDerangement
  invFun := Derangement.toCoveredChoice
  left_inv c := by
    apply Subtype.ext
    exact CoveredChoice.toDerangement_choice c
  right_inv d := by
    apply Derangement.choice_injective
    exact CoveredChoice.toDerangement_choice d.toCoveredChoice

lemma sum_derangement_totalChoiceTerm_eq_zero
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (hS : S.Nonempty) :
    (∑ d : Derangement S, totalChoiceTerm b S d.choice) = 0 := by
  classical
  apply Finset.sum_involution (s := Finset.univ)
    (f := fun d : Derangement S => totalChoiceTerm b S d.choice)
    (g := fun d _ => d.inv)
  · intro d _
    rw [totalChoiceTerm_derangement_inv b hsymm S d]
    exact F2.add_self _
  · intro d _ hdne hinv
    apply hdne
    exact totalChoiceTerm_eq_zero_of_derangement_inv_eq_self
      b hsymm hrow S hS d hinv
  · simp
  · intro d _
    exact Derangement.inv_inv d

lemma sum_coveredChoice_totalChoiceTerm_eq_zero
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (hS : S.Nonempty) :
    (∑ c : CoveredChoice S, totalChoiceTerm b S c.1) = 0 := by
  calc
    (∑ c : CoveredChoice S, totalChoiceTerm b S c.1) =
        ∑ d : Derangement S, totalChoiceTerm b S d.choice := by
          apply Fintype.sum_equiv (coveredChoiceEquivDerangement S)
          intro c
          change totalChoiceTerm b S c.1 =
            totalChoiceTerm b S c.toDerangement.choice
          exact congrArg (totalChoiceTerm b S)
            (CoveredChoice.toDerangement_choice c).symm
    _ = 0 := sum_derangement_totalChoiceTerm_eq_zero b hsymm hrow S hS

lemma sum_choice_totalChoiceTerm_eq_zero
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (hS : S.Nonempty) :
    (∑ f : Choice S, totalChoiceTerm b S f) = 0 := by
  classical
  let covers : Choice S → Prop := fun f =>
    ∀ w : {w // w ∈ S}, ∃ v, (f v : V) = w
  have hgood :
      (∑ f ∈ Finset.univ.filter covers, totalChoiceTerm b S f) = 0 := by
    calc
      (∑ f ∈ Finset.univ.filter covers, totalChoiceTerm b S f) =
          ∑ c : CoveredChoice S, totalChoiceTerm b S c.1 := by
            exact Finset.sum_subtype (Finset.univ.filter covers) (by
              intro f
              simp [covers, CoveredChoice]) (fun f => totalChoiceTerm b S f)
      _ = 0 := sum_coveredChoice_totalChoiceTerm_eq_zero b hsymm hrow S hS
  have hbad :
      (∑ f ∈ Finset.univ.filter (fun f => ¬covers f), totalChoiceTerm b S f) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hn : ¬covers f := (Finset.mem_filter.mp hf).2
    simp only [covers, not_forall, not_exists] at hn
    obtain ⟨w, hw⟩ := hn
    exact totalChoiceTerm_eq_zero_of_source_leaf b hsymm hrow S f w w rfl hw
  calc
    (∑ f : Choice S, totalChoiceTerm b S f) =
        (∑ f ∈ Finset.univ.filter covers, totalChoiceTerm b S f) +
          ∑ f ∈ Finset.univ.filter (fun f => ¬covers f), totalChoiceTerm b S f := by
            exact (Finset.sum_filter_add_sum_filter_not Finset.univ covers
              (fun f => totalChoiceTerm b S f)).symm
    _ = 0 := by rw [hgood, hbad, add_zero]

lemma sum_obstruction_product_eq_zero
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0)
    (S : Finset V) (hS : S.Nonempty) :
    (∑ x : V → Fin 3, ∏ v ∈ S, obstruction b x v) = 0 := by
  rw [sum_obstruction_product_expand]
  exact sum_choice_totalChoiceTerm_eq_zero b hsymm hrow S hS

lemma sum_one_fin3_assignments : (∑ _x : V → Fin 3, (1 : F2)) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (3 : F2) = 1 by decide]
  simp

theorem cast_solutions_card_eq_one
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0) :
    ((solutions b).card : F2) = 1 := by
  rw [cast_solutions_card]
  rw [sum_prod_one_add_expand]
  rw [Finset.sum_eq_single ∅]
  · simpa using (sum_one_fin3_assignments (V := V))
  · intro S hSpow hSne
    apply sum_obstruction_product_eq_zero b hsymm hrow S
    simpa only [Finset.nonempty_iff_ne_empty] using hSne
  · simp

theorem solutions_card_odd
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0) :
    Odd (solutions b).card :=
  ZMod.natCast_eq_one_iff_odd.mp (cast_solutions_card_eq_one b hsymm hrow)

/-- A symmetric row-cancelling interaction has a balanced choice at every vertex. -/
theorem exists_balanced
    (b : V → V → Fin 3 → Fin 3 → F2)
    (hsymm : ∀ v u a c, b v u a c = b u v c a)
    (hrow : ∀ v u a, ∑ c : Fin 3, b v u a c = 0) :
    ∃ x : V → Fin 3, ∀ v, obstruction b x v = 0 := by
  have hpos : 0 < (solutions b).card := (solutions_card_odd b hsymm hrow).pos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  refine ⟨x, ?_⟩
  simpa [solutions] using hx

end

end OddBalance

end Sabidussi

end

-- ===== Sabidussi/CyclicWord.lean =====
section

/-!
# The cyclic-word four-colouring lemma

This file is the combinatorial core of the compatibility proof.  A letter at a position records
the transition between the preceding and the current gap.  If every letter occurs at least twice,
the local patterns from `LocalPattern` and the odd balancing theorem produce colours on the gaps
such that adjacent gaps have different colours and every colour occurs evenly at each letter.
-/

namespace Sabidussi
namespace CyclicWord

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonempty cyclic word, represented with a chosen cut. -/
structure Word where
  n : ℕ
  letter : Fin (n + 1) → V

namespace Word

variable (W : Word (V := V))

/-- Positions of the cyclic word. -/
abbrev Pos := Fin (W.n + 1)

/-- The position immediately preceding `i`, cyclically. -/
def prev (i : W.Pos) : W.Pos := (finRotate (W.n + 1)).symm i

/-- Occurrences of a letter. -/
abbrev Occurrence (v : V) := {i : W.Pos // W.letter i = v}

instance (v : V) : Fintype (W.Occurrence v) :=
  Subtype.fintype fun i : W.Pos ↦ W.letter i = v

/-- The two gap colours incident with an occurrence. -/
def incidentColor (x : W.Pos → Color) {v : V} (o : W.Occurrence v) (s : Fin 2) : Color :=
  if s = 0 then x (W.prev o.1) else x o.1

/-- The desired output of the cyclic-word construction. -/
structure Coloring where
  color : W.Pos → Color
  transition_ne : ∀ i, color (W.prev i) ≠ color i
  color_even : ∀ (v : V) (z : Color),
    Even (Fintype.card {os : W.Occurrence v × Fin 2 // W.incidentColor color os.1 os.2 = z})

end Word

section LocalPattern

/-- The quadratic contribution of a finite ordered difference pattern. -/
def localQuadraticContribution (n : ℕ) (c : Fin 3) : F₂ :=
  (∑ i, quadratic (localDifference n c i)) +
    ∑ i, ∑ j, if j < i then bracket (localDifference n c i) (localDifference n c j) else 0

private theorem orderedPairSum_succ (k : ℕ) (f : Fin (k + 1) → Color) :
    (∑ i, ∑ j, if j < i then bracket (f i) (f j) else 0) =
      (∑ i : Fin k, ∑ j : Fin k,
        if j < i then bracket (f i.castSucc) (f j.castSucc) else 0) +
      ∑ j : Fin k, bracket (f (Fin.last k)) (f j.castSucc) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Fintype.sum_congr
    intro i
    rw [Fin.sum_univ_castSucc]
    rw [if_neg (not_lt_of_ge (Fin.castSucc_lt_last i).le)]
    simp
  · rw [Fin.sum_univ_castSucc]
    simp

/-- Polarization of `quadratic` over a linearly ordered finite family. -/
theorem quadratic_sum_fin (k : ℕ) (f : Fin k → Color) :
    quadratic (∑ i, f i) =
      (∑ i, quadratic (f i)) +
        ∑ i, ∑ j, if j < i then bracket (f i) (f j) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc, quadratic_add, ih (fun i ↦ f i.castSucc),
        Fin.sum_univ_castSucc, orderedPairSum_succ]
      rw [bracket_comm, ← sum_bracket_right]
      abel

/-- The recursively extended local patterns retain the quadratic cancellation of the pair and
triple base cases. -/
theorem localQuadraticContribution_eq_zero (n : ℕ) (c : Fin 3) :
    localQuadraticContribution n c = 0 := by
  unfold localQuadraticContribution
  rw [← quadratic_sum_fin]
  rw [sum_localDifference_occurrences]
  rfl

end LocalPattern

namespace Word

section Frames

variable (W : Word (V := V))

/-- An arbitrary enumeration of the occurrences of each letter, used only to transport the
explicit local patterns. -/
noncomputable def occurrenceOrderIsoFin
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v)) (v : V) :
    W.Occurrence v ≃o Fin (Fintype.card (W.Occurrence v) - 2 + 2) :=
  (Fintype.orderIsoFinOfCardEq (W.Occurrence v)
    (Nat.sub_add_cancel (hmin v)).symm).symm

/-- The difference at an occurrence for one of the three local choices. -/
noncomputable def frameDifference
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (v : V) (c : Fin 3) (o : W.Occurrence v) : Color :=
  localDifference (Fintype.card (W.Occurrence v) - 2) c (W.occurrenceOrderIsoFin hmin v o)

theorem frameDifference_ne_zero
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (v : V) (c : Fin 3) (o : W.Occurrence v) :
    W.frameDifference hmin v c o ≠ 0 := by
  exact localDifference_ne_zero _ _ _

theorem sum_frameDifference_occurrences
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v)) (v : V) (c : Fin 3) :
    ∑ o, W.frameDifference hmin v c o = 0 := by
  rw [← (W.occurrenceOrderIsoFin hmin v).symm.toEquiv.sum_comp]
  simpa [frameDifference] using sum_localDifference_occurrences
    (Fintype.card (W.Occurrence v) - 2) c

theorem sum_frameDifference_choices
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (v : V) (o : W.Occurrence v) :
    ∑ c, W.frameDifference hmin v c o = 0 := by
  exact sum_localDifference_choices _ _

theorem frameDifference_localQuadratic
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v)) (v : V) (c : Fin 3) :
    (∑ o, quadratic (W.frameDifference hmin v c o)) +
      (∑ o, ∑ p,
        if p.1 < o.1 then
          bracket (W.frameDifference hmin v c o) (W.frameDifference hmin v c p)
        else 0) = 0 := by
  let k := Fintype.card (W.Occurrence v) - 2
  let e := W.occurrenceOrderIsoFin hmin v
  change (∑ o, quadratic (localDifference k c (e o))) +
      (∑ o, ∑ p,
        if p.1 < o.1 then bracket (localDifference k c (e o)) (localDifference k c (e p))
        else 0) = 0
  have hq :
      (∑ o, quadratic (localDifference k c (e o))) =
        ∑ i : Fin (k + 2), quadratic (localDifference k c i) := by
    apply Fintype.sum_equiv e.toEquiv
    intro o
    rfl
  rw [hq]
  have hpairs :
      (∑ o, ∑ p,
        if p.1 < o.1 then bracket (localDifference k c (e o)) (localDifference k c (e p))
        else 0) =
      ∑ i : Fin (k + 2), ∑ j : Fin (k + 2),
        if j < i then bracket (localDifference k c i) (localDifference k c j) else 0 := by
    apply Fintype.sum_equiv e.toEquiv
    intro o
    apply Fintype.sum_equiv e.toEquiv
    intro p
    change (if p < o then _ else _) = (if e p < e o then _ else _)
    by_cases hpo : p < o
    · simp [hpo, (e.lt_iff_lt).mpr hpo]
    · have he : ¬ e p < e o := by simpa using hpo
      simp [hpo, he]
  rw [hpairs]
  exact localQuadraticContribution_eq_zero k c

end Frames

section Interaction

variable (W : Word (V := V))

/-- The ordered interaction between the local patterns at two letters.  The diagonal is set to
zero because the balancing theorem is phrased on all ordered pairs of letters. -/
noncomputable def interaction
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (v u : V) (cv cu : Fin 3) : F₂ :=
  if v = u then 0 else
    ∑ i : W.Occurrence v, ∑ j : W.Occurrence u,
      if j.1 < i.1 then
        bracket (W.frameDifference hmin v cv i) (W.frameDifference hmin u cu j)
      else 0

theorem interaction_symm
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (v u : V) (cv cu : Fin 3) :
    W.interaction hmin v u cv cu = W.interaction hmin u v cu cv := by
  by_cases hvu : v = u
  · subst u
    simp [interaction]
  · have hswap :
        (∑ i : W.Occurrence u, ∑ j : W.Occurrence v,
          if j.1 < i.1 then
            bracket (W.frameDifference hmin u cu i) (W.frameDifference hmin v cv j)
          else 0) =
        ∑ i : W.Occurrence v, ∑ j : W.Occurrence u,
          if i.1 < j.1 then
            bracket (W.frameDifference hmin u cu j) (W.frameDifference hmin v cv i)
          else 0 := by
      exact Finset.sum_comm
    have hsum :
        W.interaction hmin v u cv cu + W.interaction hmin u v cu cv = 0 := by
      simp only [interaction, if_neg hvu, if_neg (Ne.symm hvu)]
      rw [hswap, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      calc
        (∑ i : W.Occurrence v, ∑ j : W.Occurrence u,
          ((if j.1 < i.1 then
              bracket (W.frameDifference hmin v cv i) (W.frameDifference hmin u cu j)
            else 0) +
           if i.1 < j.1 then
              bracket (W.frameDifference hmin u cu j) (W.frameDifference hmin v cv i)
            else 0)) =
            ∑ i : W.Occurrence v, ∑ j : W.Occurrence u,
              bracket (W.frameDifference hmin v cv i) (W.frameDifference hmin u cu j) := by
                apply Fintype.sum_congr
                intro i
                apply Fintype.sum_congr
                intro j
                have hij : i.1 ≠ j.1 := by
                  intro h
                  apply hvu
                  calc
                    v = W.letter i.1 := i.2.symm
                    _ = W.letter j.1 := congrArg W.letter h
                    _ = u := j.2
                rcases lt_trichotomy j.1 i.1 with hji | heq | hij'
                · simp [hji, not_lt_of_ge hji.le]
                · exact (hij heq.symm).elim
                · rw [if_neg (not_lt_of_ge hij'.le), if_pos hij', zero_add]
                  exact bracket_comm _ _
        _ = ∑ i : W.Occurrence v,
              bracket (W.frameDifference hmin v cv i)
                (∑ j : W.Occurrence u, W.frameDifference hmin u cu j) := by
              apply Fintype.sum_congr
              intro i
              exact sum_bracket_right _ _
        _ = 0 := by rw [W.sum_frameDifference_occurrences hmin u cu]; simp
    calc
      W.interaction hmin v u cv cu = W.interaction hmin v u cv cu + 0 := by simp
      _ = W.interaction hmin v u cv cu +
          (W.interaction hmin v u cv cu + W.interaction hmin u v cu cv) := by rw [hsum]
      _ = W.interaction hmin u v cu cv := by
        rw [← add_assoc, F₂_add_self, zero_add]

theorem sum_interaction_choices
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (v u : V) (cv : Fin 3) :
    ∑ cu, W.interaction hmin v u cv cu = 0 := by
  by_cases hvu : v = u
  · subst u
    simp [interaction]
  · simp only [interaction, if_neg hvu]
    rw [Finset.sum_comm]
    apply Fintype.sum_eq_zero
    intro i
    rw [Finset.sum_comm]
    apply Fintype.sum_eq_zero
    intro j
    by_cases hji : j.1 < i.1
    · simp only [hji, if_pos]
      calc
        (∑ cu, bracket (W.frameDifference hmin v cv i)
            (W.frameDifference hmin u cu j)) =
            bracket (W.frameDifference hmin v cv i)
              (∑ cu, W.frameDifference hmin u cu j) := sum_bracket_right _ _
        _ = 0 := by rw [W.sum_frameDifference_choices hmin u j]; simp
    · simp [hji]

/-- The odd balancing theorem chooses one local frame at every letter so that every external
interaction obstruction vanishes. -/
theorem exists_balanced_choice
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v)) :
    ∃ choice : V → Fin 3,
      ∀ v, OddBalance.obstruction (W.interaction hmin) choice v = 0 := by
  exact OddBalance.exists_balanced (W.interaction hmin)
    (W.interaction_symm hmin) (W.sum_interaction_choices hmin)

end Interaction

section DifferencesAndPrefixes

variable (W : Word (V := V))

/-- Differences on all positions induced by choices of the local frames. -/
noncomputable def chosenDifference
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) (i : W.Pos) : Color :=
  W.frameDifference hmin (W.letter i) (choice (W.letter i)) ⟨i, rfl⟩

theorem chosenDifference_ne_zero
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) (i : W.Pos) :
    W.chosenDifference hmin choice i ≠ 0 := by
  exact W.frameDifference_ne_zero hmin _ _ _

theorem chosenDifference_at_occurrence
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) (v : V) (o : W.Occurrence v) :
    W.chosenDifference hmin choice o.1 = W.frameDifference hmin v (choice v) o := by
  rcases o with ⟨i, hi⟩
  subst v
  rfl

theorem sum_chosenDifference_occurrences
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) (v : V) :
    ∑ o : W.Occurrence v, W.chosenDifference hmin choice o.1 = 0 := by
  calc
    (∑ o : W.Occurrence v, W.chosenDifference hmin choice o.1) =
        ∑ o : W.Occurrence v, W.frameDifference hmin v (choice v) o := by
          apply Fintype.sum_congr
          rintro ⟨i, hi⟩
          subst v
          rfl
    _ = 0 := W.sum_frameDifference_occurrences hmin v (choice v)

theorem sum_chosenDifference
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) :
    ∑ i, W.chosenDifference hmin choice i = 0 := by
  let e := Equiv.sigmaFiberEquiv W.letter
  calc
    (∑ i, W.chosenDifference hmin choice i) =
        ∑ p : Σ v, W.Occurrence v, W.chosenDifference hmin choice p.2.1 := by
          symm
          simpa [e] using e.sum_comp (W.chosenDifference hmin choice)
    _ = ∑ v, ∑ o : W.Occurrence v, W.chosenDifference hmin choice o.1 := by
          exact Fintype.sum_sigma _
    _ = 0 := by
          apply Fintype.sum_eq_zero
          exact W.sum_chosenDifference_occurrences hmin choice

/-- Prefix integration of differences, with the cut placed immediately before position zero. -/
def prefixColor (y : W.Pos → Color) (i : W.Pos) : Color :=
  ∑ j ∈ Finset.Iic i, y j

theorem prefixColor_transition
    (y : W.Pos → Color) (htotal : ∑ i, y i = 0) (i : W.Pos) :
    W.prefixColor y (W.prev i) + W.prefixColor y i = y i := by
  by_cases hi : i = 0
  · subst i
    have hprev : W.prev 0 = Fin.last W.n := by
      apply (finRotate (W.n + 1)).injective
      simp [prev, finRotate_last]
    change (∑ j ∈ Finset.Iic (W.prev 0), y j) +
        (∑ j ∈ Finset.Iic 0, y j) = y 0
    rw [hprev, show Fin.last W.n = (⊤ : W.Pos) from rfl, Finset.Iic_top]
    change (∑ j, y j) + (∑ j ∈ Finset.Iic 0, y j) = y 0
    rw [htotal, zero_add]
    rw [show (0 : W.Pos) = ⊥ from rfl, Finset.Iic_bot]
    simp
  · have hprev : W.prev i = i - 1 := by
      exact finRotate_symm_apply i
    rw [prefixColor, prefixColor, hprev,
      Fin.Iic_sub_one_eq_Iio (Fin.pos_iff_ne_zero.mpr hi), Finset.Iic_eq_cons_Iio]
    rw [Finset.sum_cons]
    calc
      (∑ j ∈ Finset.Iio i, y j) + (y i + ∑ j ∈ Finset.Iio i, y j) =
          ((∑ j ∈ Finset.Iio i, y j) + ∑ j ∈ Finset.Iio i, y j) + y i := by abel
      _ = y i := by rw [color_add_self, zero_add]

theorem prefixColor_prev_eq_strictPrefix
    (y : W.Pos → Color) (htotal : ∑ i, y i = 0) (i : W.Pos) :
    W.prefixColor y (W.prev i) = ∑ j ∈ Finset.Iio i, y j := by
  by_cases hi : i = 0
  · subst i
    have hprev : W.prev 0 = Fin.last W.n := by
      apply (finRotate (W.n + 1)).injective
      simp [prev]
    rw [prefixColor, hprev, show Fin.last W.n = (⊤ : W.Pos) from rfl, Finset.Iic_top]
    change (∑ j, y j) = ∑ j ∈ Finset.Iio 0, y j
    rw [htotal]
    rw [show (0 : W.Pos) = ⊥ from rfl, Finset.Iio_bot]
    simp
  · have hprev : W.prev i = i - 1 := finRotate_symm_apply i
    rw [prefixColor, hprev, Fin.Iic_sub_one_eq_Iio (Fin.pos_iff_ne_zero.mpr hi)]

/-- Contribution of all earlier occurrences of `u` to occurrences of `v`. -/
def orderedLetterInteraction (y : W.Pos → Color) (v u : V) : F₂ :=
  ∑ i : W.Occurrence v, ∑ j : W.Occurrence u,
    if j.1 < i.1 then bracket (y i.1) (y j.1) else 0

/-- Partitioning earlier word positions according to their letter. -/
theorem sum_orderedLetterInteraction (y : W.Pos → Color) (v : V) :
    (∑ u, W.orderedLetterInteraction y v u) =
      ∑ i : W.Occurrence v, ∑ j ∈ Finset.Iio i.1, bracket (y i.1) (y j) := by
  unfold orderedLetterInteraction
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro i
  let e := Equiv.sigmaFiberEquiv W.letter
  calc
    (∑ u, ∑ j : W.Occurrence u,
        if j.1 < i.1 then bracket (y i.1) (y j.1) else 0) =
        ∑ p : Σ u, W.Occurrence u,
          if p.2.1 < i.1 then bracket (y i.1) (y p.2.1) else 0 := by
            symm
            exact Fintype.sum_sigma _
    _ = ∑ j : W.Pos, if j < i.1 then bracket (y i.1) (y j) else 0 := by
          apply Fintype.sum_equiv e
          rintro ⟨u, ⟨j, hj⟩⟩
          rfl
    _ = ∑ j ∈ Finset.Iio i.1, bracket (y i.1) (y j) := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext j
            simp
          · intro j hj
            rfl

theorem orderedLetterInteraction_chosen_eq_interaction
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) {v u : V} (hvu : v ≠ u) :
    W.orderedLetterInteraction (W.chosenDifference hmin choice) v u =
      W.interaction hmin v u (choice v) (choice u) := by
  unfold orderedLetterInteraction interaction
  rw [if_neg hvu]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  rw [W.chosenDifference_at_occurrence hmin choice v i,
    W.chosenDifference_at_occurrence hmin choice u j]

theorem chosen_localQuadratic
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) (v : V) :
    (∑ i : W.Occurrence v, quadratic (W.chosenDifference hmin choice i.1)) +
      W.orderedLetterInteraction (W.chosenDifference hmin choice) v v = 0 := by
  unfold orderedLetterInteraction
  simp_rw [W.chosenDifference_at_occurrence hmin choice v]
  exact W.frameDifference_localQuadratic hmin v (choice v)

theorem chosen_externalInteraction_eq_zero
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3)
    (hbalanced : ∀ v, OddBalance.obstruction (W.interaction hmin) choice v = 0)
    (v : V) :
    ∑ u ∈ Finset.univ.erase v,
      W.orderedLetterInteraction (W.chosenDifference hmin choice) v u = 0 := by
  calc
    (∑ u ∈ Finset.univ.erase v,
      W.orderedLetterInteraction (W.chosenDifference hmin choice) v u) =
        ∑ u ∈ Finset.univ.erase v,
          W.interaction hmin v u (choice v) (choice u) := by
            apply Finset.sum_congr rfl
            intro u hu
            exact W.orderedLetterInteraction_chosen_eq_interaction hmin choice
              (Ne.symm (Finset.mem_erase.mp hu).1)
    _ = OddBalance.obstruction (W.interaction hmin) choice v := rfl
    _ = 0 := hbalanced v

theorem quadratic_prefix_pair
    (y : W.Pos → Color) (htotal : ∑ i, y i = 0) (i : W.Pos) :
    quadratic (W.prefixColor y (W.prev i)) + quadratic (W.prefixColor y i) =
      quadratic (y i) + bracket (y i) (W.prefixColor y (W.prev i)) := by
  let a := W.prefixColor y (W.prev i)
  let b := W.prefixColor y i
  have hab : a + b = y i := W.prefixColor_transition y htotal i
  have hbracket : bracket a b = bracket (y i) a := by
    calc
      bracket a b = bracket b a := bracket_comm _ _
      _ = bracket (a + b) a := by
        rw [bracket_add_left, bracket_self, zero_add]
      _ = bracket (y i) a := by rw [hab]
  calc
    quadratic a + quadratic b =
        (quadratic a + quadratic b + bracket a b) + bracket a b := by
          symm
          calc
            quadratic a + quadratic b + bracket a b + bracket a b =
                (quadratic a + quadratic b) + (bracket a b + bracket a b) := by abel
            _ = quadratic a + quadratic b := by rw [F₂_add_self, add_zero]
    _ = quadratic (a + b) + bracket a b := by rw [quadratic_add]
    _ = quadratic (y i) + bracket (y i) a := by rw [hab, hbracket]

/-- The balanced interaction equations are exactly the missing quadratic moment at each letter. -/
theorem quadratic_incident_sum_eq_zero
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3)
    (hbalanced : ∀ v, OddBalance.obstruction (W.interaction hmin) choice v = 0)
    (v : V) :
    let y := W.chosenDifference hmin choice
    let x := W.prefixColor y
    ∑ os : W.Occurrence v × Fin 2, quadratic (W.incidentColor x os.1 os.2) = 0 := by
  dsimp only
  let y := W.chosenDifference hmin choice
  let x := W.prefixColor y
  have htotal : ∑ i, y i = 0 := W.sum_chosenDifference hmin choice
  have hstrict :
      (∑ i : W.Occurrence v, bracket (y i.1) (x (W.prev i.1))) =
        ∑ i : W.Occurrence v, ∑ j ∈ Finset.Iio i.1, bracket (y i.1) (y j) := by
    apply Fintype.sum_congr
    intro i
    rw [show x (W.prev i.1) = ∑ j ∈ Finset.Iio i.1, y j from
      W.prefixColor_prev_eq_strictPrefix y htotal i.1]
    change bracketRightHom (y i.1) (∑ j ∈ Finset.Iio i.1, y j) = _
    exact map_sum (bracketRightHom (y i.1)) y (Finset.Iio i.1)
  have hsplit :
      (∑ u, W.orderedLetterInteraction y v u) =
        (∑ u ∈ Finset.univ.erase v, W.orderedLetterInteraction y v u) +
          W.orderedLetterInteraction y v v := by
    exact (Finset.sum_erase_add Finset.univ
      (fun u ↦ W.orderedLetterInteraction y v u) (Finset.mem_univ v)).symm
  calc
    (∑ os : W.Occurrence v × Fin 2, quadratic (W.incidentColor x os.1 os.2)) =
        ∑ i : W.Occurrence v,
          (quadratic (x (W.prev i.1)) + quadratic (x i.1)) := by
            rw [Fintype.sum_prod_type]
            apply Fintype.sum_congr
            intro i
            rw [Fin.sum_univ_two]
            rfl
    _ = ∑ i : W.Occurrence v,
          (quadratic (y i.1) + bracket (y i.1) (x (W.prev i.1))) := by
            apply Fintype.sum_congr
            intro i
            exact W.quadratic_prefix_pair y htotal i.1
    _ = (∑ i : W.Occurrence v, quadratic (y i.1)) +
          ∑ i : W.Occurrence v, bracket (y i.1) (x (W.prev i.1)) := by
            exact Finset.sum_add_distrib
    _ = (∑ i : W.Occurrence v, quadratic (y i.1)) +
          ∑ u, W.orderedLetterInteraction y v u := by
            rw [hstrict, W.sum_orderedLetterInteraction y v]
    _ = ((∑ i : W.Occurrence v, quadratic (y i.1)) +
          W.orderedLetterInteraction y v v) +
          ∑ u ∈ Finset.univ.erase v, W.orderedLetterInteraction y v u := by
            rw [hsplit]
            abel
    _ = 0 := by
      rw [show (∑ i : W.Occurrence v, quadratic (y i.1)) +
          W.orderedLetterInteraction y v v = 0 from
            W.chosen_localQuadratic hmin choice v]
      rw [show (∑ u ∈ Finset.univ.erase v, W.orderedLetterInteraction y v u) = 0 from
        W.chosen_externalInteraction_eq_zero hmin choice hbalanced v]
      simp

theorem incident_sum_eq_zero
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v))
    (choice : V → Fin 3) (v : V) :
    let y := W.chosenDifference hmin choice
    let x := W.prefixColor y
    ∑ os : W.Occurrence v × Fin 2, W.incidentColor x os.1 os.2 = 0 := by
  dsimp only
  let y := W.chosenDifference hmin choice
  let x := W.prefixColor y
  have htotal : ∑ i, y i = 0 := W.sum_chosenDifference hmin choice
  calc
    (∑ os : W.Occurrence v × Fin 2, W.incidentColor x os.1 os.2) =
        ∑ i : W.Occurrence v, (x (W.prev i.1) + x i.1) := by
          rw [Fintype.sum_prod_type]
          apply Fintype.sum_congr
          intro i
          rw [Fin.sum_univ_two]
          rfl
    _ = ∑ i : W.Occurrence v, y i.1 := by
          apply Fintype.sum_congr
          intro i
          exact W.prefixColor_transition y htotal i.1
    _ = 0 := W.sum_chosenDifference_occurrences hmin choice v

/-- Every nonempty cyclic word in which each letter occurs at least twice has the required
four-colouring of its gaps. -/
theorem exists_coloring
    (hmin : ∀ v, 2 ≤ Fintype.card (W.Occurrence v)) : Nonempty W.Coloring := by
  obtain ⟨choice, hbalanced⟩ := W.exists_balanced_choice hmin
  let y := W.chosenDifference hmin choice
  let x := W.prefixColor y
  have htotal : ∑ i, y i = 0 := W.sum_chosenDifference hmin choice
  refine ⟨{
    color := x
    transition_ne := ?_
    color_even := ?_ }⟩
  · intro i hxeq
    apply W.chosenDifference_ne_zero hmin choice i
    calc
      y i = x (W.prev i) + x i := (W.prefixColor_transition y htotal i).symm
      _ = 0 := by rw [hxeq, color_add_self]
  · intro v z
    let f : W.Occurrence v × Fin 2 → Color :=
      fun os ↦ W.incidentColor x os.1 os.2
    have hcard : Even (Fintype.card (W.Occurrence v × Fin 2)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact ⟨Fintype.card (W.Occurrence v), by omega⟩
    have hsum : ∑ os, f os = 0 := W.incident_sum_eq_zero hmin choice v
    have hquad : ∑ os, quadratic (f os) = 0 :=
      W.quadratic_incident_sum_eq_zero hmin choice hbalanced v
    have heven := colorFiber_card_even_of_moments f hcard hsum hquad z
    rw [Fintype.card_subtype]
    simpa [colorFiber, f] using heven

end DifferencesAndPrefixes

end Word

end CyclicWord
end Sabidussi

end

-- ===== Sabidussi/LoopMultigraph.lean =====
section

/-!
# Finite endpoint multigraphs with loops

Edges are labelled objects with two numbered half-edges.  The endpoints may coincide, so loops
are represented without quotienting or special cases.  Degree and parity always count half-edge
incidences; consequently a loop contributes two incidences at its vertex.
-/

namespace Sabidussi

open scoped BigOperators

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E]

namespace EulerTour

variable [DecidableEq V] {G : LoopMultigraph V E} (T : G.EulerTour)

/-- The vertex of the transition from the previous edge into edge `i`. -/
def vertexAt (i : T.Pos) : V := G.endAt (T.edge i) (T.depart i)

/-- The vertex at which edge `i` arrives. -/
def arrivalAt (i : T.Pos) : V := G.endAt (T.edge i) (Fin.rev (T.depart i))

@[simp]
theorem next_prev (i : T.Pos) : T.next (T.prev i) = i := by
  simp [next, prev]

@[simp]
theorem prev_next (i : T.Pos) : T.prev (T.next i) = i := by
  simp [next, prev]

theorem arrival_eq_vertexAt_next (i : T.Pos) : T.arrivalAt i = T.vertexAt (T.next i) := by
  exact T.continuous i

theorem arrival_prev_eq_vertexAt (i : T.Pos) : T.arrivalAt (T.prev i) = T.vertexAt i := by
  simpa [arrivalAt, vertexAt, next, prev] using T.continuous (T.prev i)

/-- Occurrences of `v` in the cyclic transition word. -/
abbrev Occurrence (v : V) := {i : T.Pos // T.vertexAt i = v}

instance (v : V) : Fintype (T.Occurrence v) :=
  Subtype.fintype fun i : T.Pos ↦ T.vertexAt i = v

/-- The two edge ends paired at an occurrence of a transition vertex.

Side `0` is the departing end of the current edge; side `1` is the arriving end of the previous
edge.  The two numbered half-edges remain distinct even when the underlying edge is a loop.
-/
def transitionHalfEdge {v : V} (o : T.Occurrence v) : Fin 2 → HalfEdge E
  | 0 => (T.edge o.1, T.depart o.1)
  | 1 => (T.edge (T.prev o.1), Fin.rev (T.depart (T.prev o.1)))

@[simp]
theorem vertex_transitionHalfEdge {v : V} (o : T.Occurrence v) (s : Fin 2) :
    G.vertex (T.transitionHalfEdge o s) = v := by
  fin_cases s
  · exact o.2
  · change T.arrivalAt (T.prev o.1) = v
    exact (T.arrival_prev_eq_vertexAt o.1).trans o.2

/-- A transition occurrence with a chosen side, mapped to the corresponding incident half-edge. -/
def occurrenceSideToHalfEdge (v : V) : T.Occurrence v × Fin 2 → G.halfEdgesAt v :=
  fun os ↦ ⟨T.transitionHalfEdge os.1 os.2, T.vertex_transitionHalfEdge os.1 os.2⟩

/-- The underlying map from a position and transition side to an edge end. -/
def positionSideToHalfEdge : T.Pos × Fin 2 → HalfEdge E
  | (i, 0) => (T.edge i, T.depart i)
  | (i, 1) => (T.edge (T.prev i), Fin.rev (T.depart (T.prev i)))

/-- The inverse map: a departure end belongs to its own position, and an arrival end belongs to
side `1` of the next position. -/
def halfEdgeToPositionSide (h : HalfEdge E) : T.Pos × Fin 2 :=
  let i := T.edge.symm h.1
  if h.2 = T.depart i then (i, 0) else (T.next i, 1)

private theorem rev_ne_self_fin_two (i : Fin 2) : Fin.rev i ≠ i := by
  fin_cases i <;> decide

private theorem eq_rev_of_ne_fin_two {i j : Fin 2} (h : i ≠ j) : i = Fin.rev j := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.rev]

theorem halfEdgeToPositionSide_positionSideToHalfEdge (p : T.Pos × Fin 2) :
    T.halfEdgeToPositionSide (T.positionSideToHalfEdge p) = p := by
  rcases p with ⟨i, s⟩
  fin_cases s
  · simp [positionSideToHalfEdge, halfEdgeToPositionSide]
  · simp [positionSideToHalfEdge, halfEdgeToPositionSide, rev_ne_self_fin_two,
      T.next_prev]

theorem positionSideToHalfEdge_halfEdgeToPositionSide (h : HalfEdge E) :
    T.positionSideToHalfEdge (T.halfEdgeToPositionSide h) = h := by
  rcases h with ⟨e, j⟩
  let i : T.Pos := T.edge.symm e
  by_cases hj : j = T.depart i
  · subst j
    simp [halfEdgeToPositionSide, positionSideToHalfEdge, i]
  · have hrev : j = Fin.rev (T.depart i) := by
      exact eq_rev_of_ne_fin_two hj
    subst j
    simp [halfEdgeToPositionSide, positionSideToHalfEdge, i, rev_ne_self_fin_two,
      T.prev_next]

/-- Edge positions with a choice of transition side are exactly all edge ends. -/
def positionSideEquivHalfEdge : T.Pos × Fin 2 ≃ HalfEdge E where
  toFun := T.positionSideToHalfEdge
  invFun := T.halfEdgeToPositionSide
  left_inv := T.halfEdgeToPositionSide_positionSideToHalfEdge
  right_inv := T.positionSideToHalfEdge_halfEdgeToPositionSide

theorem vertex_positionSideToHalfEdge (p : T.Pos × Fin 2) :
    G.vertex (T.positionSideToHalfEdge p) = T.vertexAt p.1 := by
  rcases p with ⟨i, s⟩
  fin_cases s
  · rfl
  · change T.arrivalAt (T.prev i) = T.vertexAt i
    exact T.arrival_prev_eq_vertexAt i

/-- The two sides of all occurrences of `v` are exactly the half-edges incident with `v`. -/
def occurrenceSideEquivHalfEdgesAt (v : V) : T.Occurrence v × Fin 2 ≃ G.halfEdgesAt v :=
  (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun i : T.Pos ↦ T.vertexAt i = v)).symm |>.trans
    (T.positionSideEquivHalfEdge.subtypeEquiv fun p ↦ by
      change T.vertexAt p.1 = v ↔ G.vertex (T.positionSideToHalfEdge p) = v
      rw [T.vertex_positionSideToHalfEdge p])

/-- The degree at `v` is twice its number of occurrences in the transition word. -/
theorem degree_eq_two_mul_card_occurrence (v : V) :
    G.degree v = 2 * Fintype.card (T.Occurrence v) := by
  rw [degree, ← Fintype.card_congr (T.occurrenceSideEquivHalfEdgesAt v), Fintype.card_prod]
  simp [Nat.mul_comm]

end EulerTour

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

/-- The incidence indicator of an edge at a vertex, with both edge ends counted. -/
def edgeIncidence (v : V) (e : E) : F₂ :=
  (if G.endAt e 0 = v then 1 else 0) +
    (if G.endAt e 1 = v then 1 else 0)

/-- An edge set is even when every vertex has even degree in the induced multigraph. -/
def IsEvenEdgeSet (F : Finset E) : Prop :=
  ∀ v : V, ∑ e ∈ F, G.edgeIncidence v e = 0

/-- A (multigraph) cycle is a nonempty inclusion-minimal even edge set.

This includes singleton loops and pairs of parallel non-loop edges. -/
structure Cycle where
  edges : Finset E
  nonempty : edges.Nonempty
  even : G.IsEvenEdgeSet edges
  minimal : ∀ D : Finset E, D.Nonempty → D ⊆ edges → G.IsEvenEdgeSet D → D = edges

/-- Both incidences of a loop cancel in characteristic two. -/
theorem singleton_loop_even (e : E) (hloop : G.endAt e 0 = G.endAt e 1) :
    G.IsEvenEdgeSet {e} := by
  intro v
  simp only [Finset.sum_singleton]
  change (if G.endAt e 0 = v then 1 else 0) +
      (if G.endAt e 1 = v then 1 else 0) = 0
  rw [← hloop]
  exact CharTwo.add_self_eq_zero _

/-- A loop is a one-edge circuit in the minimal-even-set definition. -/
def loopCycle (e : E) (hloop : G.endAt e 0 = G.endAt e 1) : G.Cycle where
  edges := {e}
  nonempty := ⟨e, by simp⟩
  even := G.singleton_loop_even e hloop
  minimal := by
    intro D hDne hDsub _
    exact hDne.subset_singleton_iff.mp hDsub

private theorem even_sdiff {F D : Finset E} (hDF : D ⊆ F)
    (hF : G.IsEvenEdgeSet F) (hD : G.IsEvenEdgeSet D) :
    G.IsEvenEdgeSet (F \ D) := by
  intro v
  have hsplit := Finset.sum_sdiff hDF (f := fun e ↦ G.edgeIncidence v e)
  rw [hD v, hF v] at hsplit
  simpa using hsplit

/-- Every finite even edge set is an edge-disjoint union of multigraph cycles.  The displayed
equation records edge multiplicities and is stronger than mere equality of unions. -/
theorem decompose_even_edge_set (F : Finset E) (hF : G.IsEvenEdgeSet F) :
    ∃ L : List G.Cycle,
      ∀ e : E, (L.filter fun C ↦ e ∈ C.edges).length = if e ∈ F then 1 else 0 := by
  classical
  revert hF
  refine Finset.strongInductionOn F ?_
  intro F ih hF
  by_cases hne : F.Nonempty
  · by_cases hmin :
      (∀ D : Finset E, D.Nonempty → D ⊆ F → G.IsEvenEdgeSet D → D = F)
    · let C : G.Cycle :=
        { edges := F
          nonempty := hne
          even := hF
          minimal := hmin }
      refine ⟨[C], ?_⟩
      intro e
      by_cases he : e ∈ F <;> simp [C, he]
    · push Not at hmin
      obtain ⟨D, hDne, hDF, hDeven, hDproper⟩ := hmin
      have hDssub : D ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hDF, hDproper⟩
      have hRssub : F \ D ⊂ F := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨e, heD⟩ := hDne
        have : e ∈ F \ D := by simpa [heq] using hDF heD
        simp [heD] at this
      obtain ⟨LD, hLD⟩ := ih D hDssub hDeven
      obtain ⟨LR, hLR⟩ := ih (F \ D) hRssub (G.even_sdiff hDF hF hDeven)
      refine ⟨LD ++ LR, ?_⟩
      intro e
      rw [List.filter_append, List.length_append, hLD e, hLR e]
      by_cases heD : e ∈ D
      · have heF : e ∈ F := hDF heD
        simp [heD, heF]
      · by_cases heF : e ∈ F <;> simp [heD, heF]
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    exact ⟨[], by simp⟩

open Sabidussi

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

/-- A partition of all edge objects into circuits. -/
structure CircuitDecomposition where
  circuits : List G.Cycle
  coveredOnce : ∀ e : E, (circuits.filter fun C ↦ e ∈ C.edges).length = 1

/-- A circuit decomposition is compatible with an Euler tour when no one circuit contains both
edge objects of a transition. -/
def CircuitDecomposition.Compatible {G : LoopMultigraph V E}
    (S : G.CircuitDecomposition) (T : G.EulerTour) : Prop :=
  ∀ (i : T.Pos) (C : G.Cycle), C ∈ S.circuits →
    ¬ (T.edge (T.prev i) ∈ C.edges ∧ T.edge i ∈ C.edges)

/-- The four-colour certificate produced by the cyclic-word part of the proof. -/
structure CompatibleFourColoring (T : G.EulerTour) where
  color : E → Color
  transition_ne : ∀ i : T.Pos, color (T.edge (T.prev i)) ≠ color (T.edge i)
  color_even : ∀ z : Color,
    G.IsEvenEdgeSet (Finset.univ.filter fun e ↦ color e = z)

namespace CompatibleFourColoring

private theorem filter_flatMap_length {A B : Type*} (p : B → Bool)
    (f : A → List B) (xs : List A) :
    ((xs.flatMap f).filter p).length =
      (xs.map fun x ↦ ((f x).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Every compatible four-colouring yields a compatible circuit decomposition. -/
theorem exists_compatible_circuit_decomposition
    {T : G.EulerTour} (K : G.CompatibleFourColoring T) :
    ∃ S : G.CircuitDecomposition, S.Compatible T := by
  classical
  let support : Color → Finset E := fun z ↦ Finset.univ.filter fun e ↦ K.color e = z
  have hex : ∀ z : Color, ∃ L : List G.Cycle,
      ∀ e : E, (L.filter fun C ↦ e ∈ C.edges).length =
        if e ∈ support z then 1 else 0 := by
    intro z
    exact G.decompose_even_edge_set (support z) (K.color_even z)
  choose pieces hpieces using hex
  have hpiece_subset : ∀ (z : Color) (C : G.Cycle), C ∈ pieces z → C.edges ⊆ support z := by
    intro z C hC e he
    by_contra hnot
    have hzero : ((pieces z).filter fun D ↦ e ∈ D.edges).length = 0 := by
      simpa [hnot] using hpieces z e
    have hmem : C ∈ (pieces z).filter fun D ↦ e ∈ D.edges := by
      simpa using ⟨hC, he⟩
    have hpos : 0 < ((pieces z).filter fun D ↦ e ∈ D.edges).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
    omega
  let allPieces : List G.Cycle := Finset.univ.toList.flatMap pieces
  have hcovered : ∀ e : E,
      (allPieces.filter fun C ↦ e ∈ C.edges).length = 1 := by
    intro e
    change ((Finset.univ.toList.flatMap pieces).filter fun C ↦ e ∈ C.edges).length = 1
    rw [filter_flatMap_length]
    simp_rw [hpieces]
    simp [support]
  let S : G.CircuitDecomposition :=
    { circuits := allPieces
      coveredOnce := hcovered }
  refine ⟨S, ?_⟩
  intro i C hC htransition
  change C ∈ Finset.univ.toList.flatMap pieces at hC
  rw [List.mem_flatMap] at hC
  obtain ⟨z, hz, hCz⟩ := hC
  have hprevSupport := hpiece_subset z C hCz htransition.1
  have hcurrSupport := hpiece_subset z C hCz htransition.2
  have hprevColor : K.color (T.edge (T.prev i)) = z := by
    simpa [support] using hprevSupport
  have hcurrColor : K.color (T.edge i) = z := by
    simpa [support] using hcurrSupport
  exact K.transition_ne i (hprevColor.trans hcurrColor.symm)

end CompatibleFourColoring

end LoopMultigraph
end Sabidussi

end

-- ===== Sabidussi/LoopGraphBridge.lean =====
section

/-!
# From a cyclic word back to a loop-capable endpoint multigraph

The letters are transition vertices and the gaps are labelled edge objects.  Cyclic-word side
zero denotes the preceding gap, while Euler-tour side zero denotes the current departing
half-edge; the bridge therefore precomposes occurrence sides with `Fin.rev`.
-/

namespace Sabidussi
namespace LoopMultigraph

open Sabidussi
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- The cyclic transition word read from an Euler tour. -/
def EulerTour.eulerWord (T : G.EulerTour) : Sabidussi.CyclicWord.Word (V := V) where
  n := T.n
  letter := T.vertexAt

namespace EulerTour

variable (T : G.EulerTour)

@[simp]
theorem eulerWord_letter (i : T.Pos) : T.eulerWord.letter i = T.vertexAt i := rfl

@[simp]
theorem eulerWord_prev (i : T.Pos) : T.eulerWord.prev i = T.prev i := rfl

/-- Reversal is an equivalence on the two transition sides. -/
private def revFinTwoEquiv : Fin 2 ≃ Fin 2 :=
  Fin.rev_involutive.toPerm

/-- Occurrence sides with the cyclic-word convention are exactly the incident half-edges. -/
def wordOccurrenceSideEquivHalfEdgesAt (v : V) :
    T.eulerWord.Occurrence v × Fin 2 ≃ G.halfEdgesAt v :=
  (Equiv.prodCongr (Equiv.refl _) revFinTwoEquiv).trans
    (T.occurrenceSideEquivHalfEdgesAt v)

/-- Under the preceding equivalence, the gap incident with a word-occurrence side is the edge
underlying the corresponding half-edge. -/
theorem incidentColor_eq_halfEdgeColor
    (x : T.eulerWord.Pos → Color) {v : V}
    (os : T.eulerWord.Occurrence v × Fin 2) :
    T.eulerWord.incidentColor x os.1 os.2 =
      x (T.edge.symm ((T.wordOccurrenceSideEquivHalfEdgesAt v os).1.1)) := by
  rcases os with ⟨o, s⟩
  fin_cases s
  · change x (T.prev o.1) = x (T.edge.symm (T.edge (T.prev o.1)))
    simp
  · change x o.1 = x (T.edge.symm (T.edge o.1))
    exact congrArg x (T.edge.symm_apply_apply _).symm

/-- The coloured occurrence sides of the word and the correspondingly coloured half-edges at a
vertex are equinumerous. -/
def coloredOccurrenceSideEquivColoredHalfEdgesAt
    (C : T.eulerWord.Coloring) (v : V) (z : Color) :
    {os : T.eulerWord.Occurrence v × Fin 2 //
      T.eulerWord.incidentColor C.color os.1 os.2 = z} ≃
    {h : G.halfEdgesAt v // C.color (T.edge.symm h.1.1) = z} :=
  (T.wordOccurrenceSideEquivHalfEdgesAt v).subtypeEquiv fun os ↦ by
    rw [T.incidentColor_eq_halfEdgeColor C.color os]

private theorem sum_support_edgeIncidence_eq_sum_halfEdgesAt
    (color : E → Color) (z : Color) (v : V) :
    (∑ e ∈ (Finset.univ.filter fun e ↦ color e = z), G.edgeIncidence v e) =
      ∑ h : G.halfEdgesAt v, if color h.1.1 = z then 1 else 0 := by
  change (∑ e ∈ (Finset.univ.filter fun e ↦ color e = z), G.edgeIncidence v e) =
    ∑ h : {h : HalfEdge E // G.vertex h = v}, if color h.1.1 = z then 1 else 0
  rw [← Finset.sum_subtype (Finset.univ.filter fun h : HalfEdge E ↦ G.vertex h = v)
    (by simp) (fun h : HalfEdge E ↦ if color h.1 = z then (1 : F₂) else 0)]
  rw [Finset.sum_filter]
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro e
  rw [Fin.sum_univ_two]
  by_cases he : color e = z <;> simp [edgeIncidence, vertex, he]

private theorem isEvenEdgeSet_of_coloredHalfEdgesAt_even
    (color : E → Color)
    (heven : ∀ (v : V) (z : Color),
      Even (Fintype.card {h : G.halfEdgesAt v // color h.1.1 = z})) (z : Color) :
    G.IsEvenEdgeSet (Finset.univ.filter fun e ↦ color e = z) := by
  intro v
  rw [sum_support_edgeIncidence_eq_sum_halfEdgesAt color z v]
  rw [Finset.sum_boole]
  rw [← Fintype.card_subtype]
  exact ZMod.natCast_eq_zero_iff_even.mpr (heven v z)

/-- A cyclic-word colouring gives the graph-theoretic compatible four-colouring certificate. -/
noncomputable def compatibleFourColoringOfWordColoring
    (C : T.eulerWord.Coloring) : G.CompatibleFourColoring T where
  color := fun e ↦ C.color (T.edge.symm e)
  transition_ne := by
    intro i
    simpa using C.transition_ne i
  color_even := by
    apply isEvenEdgeSet_of_coloredHalfEdgesAt_even
    intro v z
    rw [← Fintype.card_congr (T.coloredOccurrenceSideEquivColoredHalfEdgesAt C v z)]
    exact C.color_even v z

end EulerTour

/-- Sabidussi compatibility for finite endpoint multigraphs, including loops. -/
theorem loop_sabidussi_compatibility (T : G.EulerTour)
    (hmin : ∀ v : V, 4 ≤ G.degree v) :
    ∃ S : G.CircuitDecomposition, S.Compatible T := by
  have hword : ∀ v : V, 2 ≤ Fintype.card (T.eulerWord.Occurrence v) := by
    intro v
    let e : T.eulerWord.Occurrence v ≃ T.Occurrence v := Equiv.refl _
    rw [Fintype.card_congr e]
    have hd := hmin v
    rw [T.degree_eq_two_mul_card_occurrence v] at hd
    omega
  obtain ⟨C⟩ := T.eulerWord.exists_coloring hword
  exact (T.compatibleFourColoringOfWordColoring C).exists_compatible_circuit_decomposition

end LoopMultigraph
end Sabidussi

end

/-! ### Bridge from the endpoint-multigraph theorem to the statement of this problem -/

namespace OMA.SabidussiBridge

open Sabidussi Sabidussi.LoopMultigraph
open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The endpoint multigraph read off from a closed tour: edge `τ i` has end `0` at `w i` and
end `1` at `w (i + 1)`. -/
def tourGraph {n : ℕ} (τ : Fin (n + 1) ≃ E) (w : Fin (n + 1) → V) : LoopMultigraph V E where
  endAt e k := if k = 0 then w (τ.symm e) else w (finRotate (n + 1) (τ.symm e))

section

variable {n : ℕ} (τ : Fin (n + 1) ≃ E) (w : Fin (n + 1) → V)

theorem endAt_zero (e : E) : (tourGraph τ w).endAt e 0 = w (τ.symm e) := by
  simp [tourGraph]

theorem endAt_one (e : E) :
    (tourGraph τ w).endAt e 1 = w (finRotate (n + 1) (τ.symm e)) := by
  simp [tourGraph]

/-- The tour as an Euler tour of `tourGraph`: every edge is left through its end `0`. -/
def tourOf : (tourGraph τ w).EulerTour where
  n := n
  edge := τ
  depart := fun _ => 0
  continuous := by
    intro i
    have h1 : Fin.rev (0 : Fin 2) = 1 := by decide
    rw [h1, endAt_one, endAt_zero, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable (ends : E → Sym2 V)

theorem ends_eq (hτ : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i))) (e : E) :
    ends e = s((tourGraph τ w).endAt e 0, (tourGraph τ w).endAt e 1) := by
  rw [endAt_zero, endAt_one, ← hτ (τ.symm e), Equiv.apply_symm_apply]

theorem endAt_ne (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hτ : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i))) (e : E) :
    (tourGraph τ w).endAt e 0 ≠ (tourGraph τ w).endAt e 1 := by
  intro h
  apply hloop e
  rw [ends_eq τ w ends hτ e, h]
  exact Sym2.mk_isDiag_iff.mpr rfl

theorem ite_add_ite (v a b : V) (hab : a ≠ b) :
    ((if a = v then (1 : F₂) else 0) + (if b = v then 1 else 0)) =
      if v = a ∨ v = b then 1 else 0 := by
  by_cases ha : a = v
  · have hb : ¬ b = v := fun hb => hab (ha.trans hb.symm)
    rw [if_pos ha, if_neg hb, if_pos (Or.inl ha.symm), add_zero]
  · by_cases hb : b = v
    · rw [if_neg ha, if_pos hb, if_pos (Or.inr hb.symm), zero_add]
    · rw [if_neg ha, if_neg hb,
        if_neg (not_or.mpr ⟨fun h => ha h.symm, fun h => hb h.symm⟩), add_zero]

theorem edgeIncidence_eq (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hτ : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i))) (v : V) (e : E) :
    (tourGraph τ w).edgeIncidence v e = if v ∈ ends e then 1 else 0 := by
  have hne := endAt_ne τ w ends hloop hτ e
  have hmem : (v ∈ ends e) ↔
      (v = (tourGraph τ w).endAt e 0 ∨ v = (tourGraph τ w).endAt e 1) := by
    rw [ends_eq τ w ends hτ e, Sym2.mem_iff]
  rw [if_congr hmem rfl rfl]
  exact ite_add_ite v _ _ hne

theorem isEvenEdgeSet_iff (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hτ : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i))) (F : Finset E) :
    (tourGraph τ w).IsEvenEdgeSet F ↔ IsEven ends F := by
  unfold LoopMultigraph.IsEvenEdgeSet IsEven
  refine forall_congr' fun v => ?_
  rw [Finset.sum_congr rfl fun e _ => edgeIncidence_eq τ w ends hloop hτ v e,
    Finset.sum_boole]
  exact ZMod.natCast_eq_zero_iff_even

theorem card_le_degree (hτ : ∀ i, ends (τ i) = s(w i, w (finRotate (n + 1) i))) (v : V) :
    (Finset.univ.filter fun e => v ∈ ends e).card ≤ (tourGraph τ w).degree v := by
  let s := Finset.univ.filter fun e => v ∈ ends e
  let g : E → Fin 2 := fun e => if (tourGraph τ w).endAt e 0 = v then 0 else 1
  have hg : ∀ x : s, (tourGraph τ w).endAt x.1 (g x.1) = v := by
    intro x
    have hmem : v ∈ ends x.1 := (Finset.mem_filter.mp x.2).2
    rw [ends_eq τ w ends hτ x.1, Sym2.mem_iff] at hmem
    show (tourGraph τ w).endAt x.1 (if (tourGraph τ w).endAt x.1 0 = v then 0 else 1) = v
    split_ifs with h
    · exact h
    · rcases hmem with h' | h'
      · exact absurd h'.symm h
      · exact h'.symm
  let f : s → (tourGraph τ w).halfEdgesAt v := fun x => ⟨(x.1, g x.1), hg x⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun y : (tourGraph τ w).halfEdgesAt v => y.1.1) hab
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card ((tourGraph τ w).halfEdgesAt v) := Fintype.card_le_of_injective f hf

end

end OMA.SabidussiBridge

open Sabidussi Sabidussi.LoopMultigraph OMA.SabidussiBridge in
theorem OMA.solution : type_of% @OMA.S_opg_decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_pr.main := by
  intro V E _ _ _ _ ends hloop hdeg m τ w hτ
  cases m with
  | zero =>
    refine ⟨∅, by simp, fun e => (τ.symm e).elim0, by simp⟩
  | succ n =>
    have hmin : ∀ v, 4 ≤ (tourGraph τ w).degree v :=
      fun v => (hdeg v).trans (card_le_degree τ w ends hτ v)
    obtain ⟨S, hS⟩ := loop_sabidussi_compatibility (tourOf τ w) hmin
    refine ⟨(S.circuits.map fun C => C.edges).toFinset, ?_, ?_, ?_⟩
    · intro C hC
      simp only [List.mem_toFinset, List.mem_map] at hC
      obtain ⟨c, -, rfl⟩ := hC
      refine ⟨c.nonempty, (isEvenEdgeSet_iff τ w ends hloop hτ _).mp c.even, ?_⟩
      intro C' hsub hne hev
      exact c.minimal C' hne hsub ((isEvenEdgeSet_iff τ w ends hloop hτ _).mpr hev)
    · intro e
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (S.coveredOnce e)
      have hcmem : c ∈ S.circuits.filter (fun C => e ∈ C.edges) := by
        rw [hc]
        exact List.mem_singleton_self c
      rw [List.mem_filter] at hcmem
      refine ⟨c.edges, ⟨?_, ?_⟩, ?_⟩
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hcmem.1, rfl⟩)
      · simpa using hcmem.2
      · rintro C' ⟨hC', heC'⟩
        simp only [List.mem_toFinset, List.mem_map] at hC'
        obtain ⟨c', hc'mem, rfl⟩ := hC'
        have hc' : c' ∈ S.circuits.filter (fun C => e ∈ C.edges) :=
          List.mem_filter.mpr ⟨hc'mem, by simpa using heC'⟩
        rw [hc, List.mem_singleton] at hc'
        rw [hc']
    · intro C hC i
      simp only [List.mem_toFinset, List.mem_map] at hC
      obtain ⟨c, hcmem, rfl⟩ := hC
      have h := hS (finRotate (n + 1) i) c hcmem
      have hprev : (tourOf τ w).prev (finRotate (n + 1) i) = i :=
        (finRotate (n + 1)).symm_apply_apply i
      rw [hprev] at h
      exact h
