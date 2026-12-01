import OMAStatements.S_opg_fat_4_polytopes

/-!
# Fat 4-polytopes: Euler–Poincaré and vertex–facet incidence reduction

Splits Ziegler's bounded-fatness problem (`OMA.S_opg_fat_4_polytopes.main`) into three classical
theorems of convex polytope theory plus the equivalent bipartite vertex–facet incidence bound:

* `H1` (4D Euler–Poincaré relation): for every convex 4-polytope `P`, `f₀ + f₂ = f₁ + f₃`.
* `H2` (diamond property for ridges): every 2-face of a convex 4-polytope lies in at least two
  distinct facets (3-faces).
* `H3` (3D Euler bound on facets): every facet `G` of a convex 4-polytope contains at most
  `2 * v(G)` ridges, where `v(G)` is the number of vertices of `P` lying in `G`.
* `H4` (open core, equivalent to bounded fatness): there exists a uniform constant `C` such that
  every convex 4-polytope `P` has at most `C * (f₀ + f₃)` vertex–facet incidences `f₀₃(P)`.

`main` proves directly that every exposed face of `convexHull ℝ S` is the convex hull of its
intersection with `S` (hence the face lattice is finite), double-counts ridge–facet incidences
using `H2` and `H3` to obtain `f₂ ≤ f₀₃`, and combines with `H1` and `H4` to bound `fatness P`
by `2 * max C 0 + 1`.
-/

-- Reduction opg-fat-4-polytopes.R1 of Fat 4-polytopes
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_fat_4_polytopes_R1

open OMA.S_opg_fat_4_polytopes

/-- 4D Euler–Poincaré relation: every convex 4-polytope satisfies `f₀ + f₂ = f₁ + f₃`. -/
def H1 : Prop :=
  ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    faceCount (convexHull ℝ (S : Set E)) 0 + faceCount (convexHull ℝ (S : Set E)) 2 =
      faceCount (convexHull ℝ (S : Set E)) 1 + faceCount (convexHull ℝ (S : Set E)) 3

/-- Diamond property for ridges of convex 4-polytopes: every 2-face is contained in at least two
distinct 3-faces (facets). -/
def H2 : Prop :=
  ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    ∀ R : Set E,
      IsExposed ℝ (convexHull ℝ (S : Set E)) R →
      R.Nonempty →
      Module.finrank ℝ (affineSpan ℝ R).direction = 2 →
      ∃ G₁ G₂ : Set E,
        G₁ ≠ G₂ ∧
        IsExposed ℝ (convexHull ℝ (S : Set E)) G₁ ∧
        G₁.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ G₁).direction = 3 ∧
        R ⊆ G₁ ∧
        IsExposed ℝ (convexHull ℝ (S : Set E)) G₂ ∧
        G₂.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ G₂).direction = 3 ∧
        R ⊆ G₂

/-- 3D Euler upper bound on each facet of a convex 4-polytope: a facet `G` contains at most twice
as many 2-faces of `P` as 0-faces of `P`. -/
def H3 : Prop :=
  ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    ∀ G : Set E,
      IsExposed ℝ (convexHull ℝ (S : Set E)) G →
      G.Nonempty →
      Module.finrank ℝ (affineSpan ℝ G).direction = 3 →
      {R : Set E | IsExposed ℝ (convexHull ℝ (S : Set E)) R ∧ R.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ R).direction = 2 ∧ R ⊆ G}.ncard ≤
        2 * {v : Set E | IsExposed ℝ (convexHull ℝ (S : Set E)) v ∧ v.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ v).direction = 0 ∧ v ⊆ G}.ncard

/-- Open core (equivalent to bounded fatness): there is a uniform linear upper bound on the
number of vertex–facet incidences `f₀₃(P)` in terms of `f₀(P) + f₃(P)`. -/
def H4 : Prop :=
  ∃ C : ℝ, ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    ({p : Set E × Set E |
        IsExposed ℝ (convexHull ℝ (S : Set E)) p.1 ∧ p.1.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ p.1).direction = 0 ∧
        IsExposed ℝ (convexHull ℝ (S : Set E)) p.2 ∧ p.2.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ p.2).direction = 3 ∧
        p.1 ⊆ p.2}.ncard : ℝ) ≤
      C * ((faceCount (convexHull ℝ (S : Set E)) 0 +
        faceCount (convexHull ℝ (S : Set E)) 3 : ℕ) : ℝ)

lemma exposed_eq_convexHull_inter (S : Finset E) {F : Set E}
    (hF : IsExposed ℝ (convexHull ℝ (S : Set E)) F) :
    F = convexHull ℝ ((S : Set E) ∩ F) := by
  classical
  obtain rfl | hne := F.eq_empty_or_nonempty
  · simp
  refine Set.Subset.antisymm ?_
    (convexHull_min Set.inter_subset_right (hF.convex (convex_convexHull ℝ (S : Set E))))
  obtain ⟨l, hlF⟩ := hF hne
  intro x hx
  have hxP : x ∈ convexHull ℝ (S : Set E) := hF.subset hx
  rw [Finset.convexHull_eq] at hxP
  rcases hxP with ⟨w, hw₀, hw₁, hx_eq⟩
  have hx_sum : ∑ y ∈ S, w y • y = x := by
    simpa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] using hx_eq
  have hlx : l x = ∑ y ∈ S, w y * l y := by
    rw [← hx_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, smul_eq_mul]
  have hle : ∀ y ∈ S, l y ≤ l x := by
    intro y hy
    have hx' : x ∈ {z ∈ convexHull ℝ (S : Set E) | ∀ u ∈ convexHull ℝ (S : Set E), l u ≤ l z} :=
      hlF ▸ hx
    exact hx'.2 y (subset_convexHull ℝ (S : Set E) hy)
  have hterm_nonneg : ∀ y ∈ S, 0 ≤ w y * (l x - l y) := by
    intro y hy
    exact mul_nonneg (hw₀ y hy) (sub_nonneg.mpr (hle y hy))
  have hsum_zero : ∑ y ∈ S, w y * (l x - l y) = 0 := by
    calc
      ∑ y ∈ S, w y * (l x - l y)
          = (∑ y ∈ S, w y) * l x - ∑ y ∈ S, w y * l y := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 1 * l x - l x := by rw [hw₁, ← hlx]
      _ = 0 := by ring
  have hterm_zero : ∀ y ∈ S, w y * (l x - l y) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  let T : Finset E := S.filter (fun y => y ∈ F)
  have hw_zero_not_mem : ∀ y ∈ S, y ∉ T → w y = 0 := by
    intro y hy hyT
    by_contra hwy
    have hdiff : l x - l y = 0 := (mul_eq_zero.mp (hterm_zero y hy)).resolve_left hwy
    have hly : l y = l x := by linarith
    have hyF : y ∈ F := by
      rw [hlF]
      refine ⟨subset_convexHull ℝ (S : Set E) hy, fun u hu => ?_⟩
      rw [hly]
      have hx' : x ∈ {z ∈ convexHull ℝ (S : Set E) | ∀ u ∈ convexHull ℝ (S : Set E), l u ≤ l z} :=
        hlF ▸ hx
      exact hx'.2 u hu
    exact hyT (Finset.mem_filter.mpr ⟨hy, hyF⟩)
  have hT_sum : ∑ y ∈ T, w y = 1 := by
    rw [← hw₁]
    exact Finset.sum_subset (Finset.filter_subset _ S) hw_zero_not_mem
  have hT_cm : T.centerMass w id = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hT_sum, ← hx_sum]
    refine Finset.sum_subset (Finset.filter_subset _ S) fun y hy hyT => ?_
    simp [hw_zero_not_mem y hy hyT]
  have hT_mem : x ∈ convexHull ℝ (T : Set E) := by
    rw [← hT_cm]
    exact T.centerMass_mem_convexHull (fun y hy => hw₀ y (Finset.mem_of_mem_filter y hy))
      (by linarith) (fun y hy => by exact Finset.mem_coe.mpr hy)
  have hT_coe : (T : Set E) = (S : Set E) ∩ F := by
    ext y
    simp [T]
  rwa [hT_coe] at hT_mem

lemma finite_exposed (S : Finset E) :
    {F : Set E | IsExposed ℝ (convexHull ℝ (S : Set E)) F}.Finite := by
  classical
  have hsub : {F : Set E | IsExposed ℝ (convexHull ℝ (S : Set E)) F} ⊆
      (fun T : Finset E => convexHull ℝ (T : Set E)) '' (S.powerset : Set (Finset E)) := by
    intro F hF
    refine ⟨S.filter (fun y => y ∈ F), ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ S))
    · have hcoe : ((S.filter (fun y => y ∈ F) : Finset E) : Set E) = (S : Set E) ∩ F := by
        ext y
        simp
      dsimp only
      rw [hcoe]
      exact (exposed_eq_convexHull_inter S hF).symm
  exact ((S.powerset.finite_toSet).image _).subset hsub

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_fat_4_polytopes.main := by
  classical
  intro h1 h2 h3 h4
  rcases h4 with ⟨C, hC⟩
  refine ⟨2 * max C 0 + 1, fun S hS => ?_⟩
  let P : Set E := convexHull ℝ (S : Set E)
  let V : Set (Set E) :=
    {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 0}
  let Rset : Set (Set E) :=
    {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 2}
  let Gset : Set (Set E) :=
    {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 3}
  let I03 : Set (Set E × Set E) :=
    {p : Set E × Set E |
      IsExposed ℝ P p.1 ∧ p.1.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ p.1).direction = 0 ∧
      IsExposed ℝ P p.2 ∧ p.2.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ p.2).direction = 3 ∧
      p.1 ⊆ p.2}
  have hExp_fin : {F : Set E | IsExposed ℝ P F}.Finite := finite_exposed S
  have hV_fin : V.Finite := hExp_fin.subset fun _ h => h.1
  have hR_fin : Rset.Finite := hExp_fin.subset fun _ h => h.1
  have hG_fin : Gset.Finite := hExp_fin.subset fun _ h => h.1
  have hI03_fin : I03.Finite := (hV_fin.prod hG_fin).subset fun p hp =>
    ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩⟩
  let Vf : Finset (Set E) := hV_fin.toFinset
  let Rf : Finset (Set E) := hR_fin.toFinset
  let Gf : Finset (Set E) := hG_fin.toFinset
  let I23f : Finset (Set E × Set E) := (Rf ×ˢ Gf).filter (fun p => p.1 ⊆ p.2)
  have hI23_left : I23f.card = ∑ R ∈ Rf, (Gf.filter (fun G => R ⊆ G)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.card_filter]
  have hI23_right : I23f.card = ∑ G ∈ Gf, (Rf.filter (fun R => R ⊆ G)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.card_filter]
  have hlower : 2 * Rf.card ≤ I23f.card := by
    rw [hI23_left]
    calc
      2 * Rf.card = ∑ _R ∈ Rf, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ R ∈ Rf, (Gf.filter (fun G => R ⊆ G)).card := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRm : R ∈ Rset := hR_fin.mem_toFinset.mp hR
          rcases h2 S hS R hRm.1 hRm.2.1 hRm.2.2 with
            ⟨G₁, G₂, hne, hG₁e, hG₁n, hG₁d, hRG₁, hG₂e, hG₂n, hG₂d, hRG₂⟩
          have h1lt : 1 < (Gf.filter (fun G => R ⊆ G)).card := by
            rw [Finset.one_lt_card]
            exact ⟨G₁, Finset.mem_filter.mpr ⟨hG_fin.mem_toFinset.mpr ⟨hG₁e, hG₁n, hG₁d⟩, hRG₁⟩,
              G₂, Finset.mem_filter.mpr ⟨hG_fin.mem_toFinset.mpr ⟨hG₂e, hG₂n, hG₂d⟩, hRG₂⟩, hne⟩
          omega
  have hupper : I23f.card ≤ 2 * ∑ G ∈ Gf, (Vf.filter (fun v => v ⊆ G)).card := by
    rw [hI23_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun G hG => ?_
    have hGm : G ∈ Gset := hG_fin.mem_toFinset.mp hG
    let RG : Set (Set E) :=
      {R : Set E | IsExposed ℝ P R ∧ R.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ R).direction = 2 ∧ R ⊆ G}
    let VG : Set (Set E) :=
      {v : Set E | IsExposed ℝ P v ∧ v.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ v).direction = 0 ∧ v ⊆ G}
    have hRG_fin : RG.Finite := hR_fin.subset fun R hR => ⟨hR.1, hR.2.1, hR.2.2.1⟩
    have hVG_fin : VG.Finite := hV_fin.subset fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩
    have hRG_eq : Rf.filter (fun R => R ⊆ G) = hRG_fin.toFinset := by
      ext R
      simp [Rf, Rset, RG, and_assoc]
    have hVG_eq : Vf.filter (fun v => v ⊆ G) = hVG_fin.toFinset := by
      ext v
      simp [Vf, V, VG, and_assoc]
    rw [hRG_eq, hVG_eq, ← Set.ncard_eq_toFinset_card RG hRG_fin,
      ← Set.ncard_eq_toFinset_card VG hVG_fin]
    exact h3 S hS G hGm.1 hGm.2.1 hGm.2.2
  have hI03_sum : ∑ G ∈ Gf, (Vf.filter (fun v => v ⊆ G)).card = I03.ncard := by
    have hcard_prod : ((Vf ×ˢ Gf).filter (fun p => p.1 ⊆ p.2)).card =
        ∑ G ∈ Gf, (Vf.filter (fun v => v ⊆ G)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.card_filter]
    rw [← hcard_prod, Set.ncard_eq_toFinset_card I03 hI03_fin]
    congr 1
    ext ⟨v, G⟩
    simp [Vf, Gf, V, Gset, I03, and_assoc]
  have hf2_eq : faceCount P 2 = Rf.card := by
    change Rset.ncard = Rf.card
    exact Set.ncard_eq_toFinset_card Rset hR_fin
  have hf2_le : faceCount P 2 ≤ I03.ncard := by
    rw [hf2_eq]
    rw [hI03_sum] at hupper
    omega
  have heuler : faceCount P 0 + faceCount P 2 = faceCount P 1 + faceCount P 3 := h1 S hS
  have hf12_nat : faceCount P 1 + faceCount P 2 ≤
      2 * I03.ncard + (faceCount P 0 + faceCount P 3) := by
    omega
  have hI03_bound : (I03.ncard : ℝ) ≤ C * ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) :=
    hC S hS
  have hnum : ((faceCount P 1 + faceCount P 2 : ℕ) : ℝ) ≤
      (2 * max C 0 + 1) * ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) := by
    have hnat_real : ((faceCount P 1 + faceCount P 2 : ℕ) : ℝ) ≤
        2 * (I03.ncard : ℝ) + ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) := by
      exact_mod_cast hf12_nat
    have hd_nonneg : (0 : ℝ) ≤ ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) := by positivity
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hmul : C * ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) ≤
        max C 0 * ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le hd_nonneg
    linarith
  change ((faceCount P 1 + faceCount P 2 : ℕ) : ℝ) /
      ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) ≤ 2 * max C 0 + 1
  by_cases hd0 : ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) = 0
  · rw [hd0, div_zero]
    have : (0 : ℝ) ≤ max C 0 := le_max_right C 0
    linarith
  · have hd_pos : 0 < ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hd0)
    exact (div_le_iff₀ hd_pos).mpr hnum

end OMA.R_opg_fat_4_polytopes_R1
