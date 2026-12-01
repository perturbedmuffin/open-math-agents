import FormalConjectures.OptimizationConstants.«6a»

/-!
Identify elements that occur in the same members. For the resulting separating family,
the maximum frequency is at least the ground-set size, by Falgas-Ravry's argument.
See Victor Falgas-Ravry, Minimal weight in union-closed families, arXiv:1101.2589.
Removing a minimal member from an even-sized family gives an odd-sized family
whose Frankl element works for the original family. The two hypotheses concern dense
separating families of odd cardinality, distinguished by their smallest nonempty member.
-/

namespace OMA.R_Constant6a_c6a_eq_half_R2

open Finset

/-- The dense separating case with a nonempty member of size at most four. -/
def H1 : Prop :=
  ∀ A : Finset (Finset ℕ),
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    Set.InjOn (fun x => A.filter (fun X => x ∈ X)) ((A.sup id : Finset ℕ) : Set ℕ) →
    Odd A.card → 2 * (A.sup id).card < A.card →
    (∃ X ∈ A, X.Nonempty ∧ X.card ≤ 4) →
    ∃ x, A.card ≤ 2 * (A.filter (fun X => x ∈ X)).card

/-- The dense separating case with every nonempty member of size at least five. -/
def H2 : Prop :=
  ∀ A : Finset (Finset ℕ),
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    Set.InjOn (fun x => A.filter (fun X => x ∈ X)) ((A.sup id : Finset ℕ) : Set ℕ) →
    Odd A.card → 2 * (A.sup id).card < A.card →
    (∃ X ∈ A, X.Nonempty) → (∀ X ∈ A, X.Nonempty → 5 ≤ X.card) →
    ∃ x, A.card ≤ 2 * (A.filter (fun X => x ∈ X)).card

lemma compress {A : Finset (Finset ℕ)}
    (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (hA : ∃ X ∈ A, X.Nonempty) :
    ∃ B : Finset (Finset ℕ), B.card = A.card ∧ (∃ X ∈ B, X.Nonempty) ∧
      (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) ∧
      Set.InjOn (fun x => B.filter (fun X => x ∈ X)) ((B.sup id : Finset ℕ) : Set ℕ) ∧
      ∀ x, (B.filter (fun X => x ∈ X)).card ≤ (A.filter (fun X => x ∈ X)).card := by
  let U := A.sup id
  let col (x : ℕ) := A.filter (fun X => x ∈ X)
  let rep (D : Finset (Finset ℕ)) := sInf {x : ℕ | x ∈ U ∧ col x = D}
  let R := U.image (rep ∘ col)
  let p (X : Finset ℕ) := X ∩ R
  let B := A.image p
  have rep_spec {x : ℕ} (hx : x ∈ U) : rep (col x) ∈ U ∧ col (rep (col x)) = col x :=
    Nat.sInf_mem (s := {y : ℕ | y ∈ U ∧ col y = col x}) ⟨x, hx, rfl⟩
  have col_iff {x y : ℕ} (h : col x = col y) {X : Finset ℕ} (hX : X ∈ A) :
      x ∈ X ↔ y ∈ X := by
    have hmem : X ∈ col x ↔ X ∈ col y := by rw [h]
    simpa [col, hX] using hmem
  have rep_mem {x : ℕ} (hx : x ∈ U) : rep (col x) ∈ R := mem_image_of_mem _ hx
  have fixed {x : ℕ} (hx : x ∈ R) : rep (col x) = x := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    change rep (col (rep (col y))) = rep (col y)
    rw [(rep_spec hy).2]
  have p_inj : Set.InjOn p (A : Set (Finset ℕ)) := by
    intro X hX Y hY hXY
    ext x
    by_cases hx : x ∈ U
    · have hxR := rep_mem hx
      have hcol := (rep_spec hx).2
      rw [← col_iff hcol hX, ← col_iff hcol hY]
      have he : rep (col x) ∈ p X ↔ rep (col x) ∈ p Y := by rw [hXY]
      simpa [p, hxR] using he
    · have hxX : x ∉ X := fun h => hx (mem_sup.mpr ⟨X, hX, h⟩)
      have hxY : x ∉ Y := fun h => hx (mem_sup.mpr ⟨Y, hY, h⟩)
      simp [hxX, hxY]
  refine ⟨B, card_image_of_injOn p_inj, ?_, ?_, ?_, ?_⟩
  · obtain ⟨X, hX, x, hx⟩ := hA
    have hxU : x ∈ U := mem_sup.mpr ⟨X, hX, hx⟩
    exact ⟨p X, mem_image_of_mem _ hX, rep (col x),
      mem_inter.mpr ⟨(col_iff (rep_spec hxU).2 hX).mpr hx, rep_mem hxU⟩⟩
  · intro S hS T hT
    obtain ⟨X, hX, hXS⟩ := mem_image.mp hS
    obtain ⟨Y, hY, hYT⟩ := mem_image.mp hT
    refine mem_image.mpr ⟨X ∪ Y, hU X hX Y hY, ?_⟩
    rw [← hXS, ← hYT]
    ext a
    simp only [p, mem_inter, mem_union]
    tauto
  · intro x hx y hy h
    change B.filter (fun X => x ∈ X) = B.filter (fun X => y ∈ X) at h
    have memR {z : ℕ} (hz : z ∈ B.sup id) : z ∈ R := by
      obtain ⟨X, hX, hzX⟩ := mem_sup.mp hz
      obtain ⟨Y, _, rfl⟩ := mem_image.mp hX
      exact (mem_inter.mp hzX).2
    have hxR := memR hx
    have hyR := memR hy
    have hcol : col x = col y := by
      ext X
      by_cases hX : X ∈ A
      · have hpX : p X ∈ B := mem_image_of_mem _ hX
        have he : p X ∈ B.filter (fun Y => x ∈ Y) ↔
            p X ∈ B.filter (fun Y => y ∈ Y) := by rw [h]
        simpa [col, p, hX, hpX, hxR, hyR] using he
      · simp [col, hX]
    rw [← fixed hxR, ← fixed hyR, hcol]
  · intro x
    have hsub : B.filter (fun X => x ∈ X) ⊆ (A.filter (fun X => x ∈ X)).image p := by
      intro X hX
      obtain ⟨hXB, hxX⟩ := mem_filter.mp hX
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hXB
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hY, (mem_inter.mp hxX).1⟩)
    exact (card_le_card hsub).trans card_image_le

lemma sup_mem_closed {A B : Finset (Finset ℕ)}
    (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (hBA : B ⊆ A) (hB : B.Nonempty) :
    B.sup id ∈ A := by
  induction B using Finset.induction_on with
  | empty => simp at hB
  | @insert X B hX ih =>
    have hXA : X ∈ A := hBA (mem_insert_self X B)
    by_cases hBn : B.Nonempty
    · rw [sup_insert]
      exact hU _ hXA _ (ih ((subset_insert X B).trans hBA) hBn)
    · have hBe := not_nonempty_iff_eq_empty.mp hBn
      simpa [hBe] using hXA

/-- In a separating family, some element occurs at least as often as the ground-set size. -/
lemma ground_bound {A : Finset (Finset ℕ)}
    (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (hsep : Set.InjOn (fun x => A.filter (fun X => x ∈ X)) ((A.sup id : Finset ℕ) : Set ℕ))
    (hA : ∃ X ∈ A, X.Nonempty) :
    ∃ x, (A.sup id).card ≤ (A.filter (fun X => x ∈ X)).card := by
  let U := A.sup id
  let col (x : ℕ) := A.filter (fun X => x ∈ X)
  let omitting (x : ℕ) := A.filter (fun X => x ∉ X)
  let avoid (x : ℕ) := (omitting x).sup id
  obtain ⟨X, hX, a, ha⟩ := hA
  have hUn : U.Nonempty := ⟨a, mem_sup.mpr ⟨X, hX, ha⟩⟩
  obtain ⟨z, hz, hmax⟩ := exists_max_image U (fun x => (col x).card) hUn
  have avoids (x : ℕ) : x ∉ avoid x := by
    intro hx
    obtain ⟨Y, hY, hxY⟩ := mem_sup.mp hx
    exact (mem_filter.mp hY).2 hxY
  have not_full {x : ℕ} (hx : x ∈ U) : avoid x ≠ U := fun h => avoids x (h.symm ▸ hx)
  have recovers (x : ℕ) {Y : Finset ℕ} (hY : Y ∈ A) : x ∉ Y ↔ Y ⊆ avoid x :=
    ⟨fun hx => le_sup (f := id) (mem_filter.mpr ⟨hY, hx⟩),
      fun h hx => avoids x (h hx)⟩
  have witness {x : ℕ} (hx : x ∈ U) (hxz : x ≠ z) : ∃ Y ∈ omitting x, z ∈ Y := by
    by_contra! hn
    have hsub : col z ⊆ col x := by
      intro Y hY
      obtain ⟨hYA, hzY⟩ := mem_filter.mp hY
      by_cases hxY : x ∈ Y
      · exact mem_filter.mpr ⟨hYA, hxY⟩
      · exact (hn Y (mem_filter.mpr ⟨hYA, hxY⟩) hzY).elim
    exact hxz (hsep hx hz (eq_of_subset_of_card_le hsub (hmax x hx)).symm)
  let send (x : ℕ) := if x = z then U else avoid x
  refine ⟨z, card_le_card_of_injOn send ?_ ?_⟩
  · intro x hx
    change send x ∈ col z
    by_cases hxz : x = z
    · have hmem : U ∈ col z := mem_filter.mpr ⟨sup_mem_closed hU Subset.rfl ⟨X, hX⟩, hz⟩
      simpa [send, hxz] using hmem
    · obtain ⟨Y, hY, hzY⟩ := witness hx hxz
      have hg : avoid x ∈ A := sup_mem_closed hU (filter_subset ..) ⟨Y, hY⟩
      have hzg : z ∈ avoid x := mem_sup.mpr ⟨Y, hY, hzY⟩
      have hmem : avoid x ∈ col z := mem_filter.mpr ⟨hg, hzg⟩
      simpa [send, hxz] using hmem
  · intro x hx y hy hxy
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · exact hxz.trans hyz.symm
    · exact (not_full hy (by simpa [send, hxz, hyz] using hxy.symm)).elim
    · exact (not_full hx (by simpa [send, hxz, hyz] using hxy)).elim
    · have he : avoid x = avoid y := by simpa [send, hxz, hyz] using hxy
      apply hsep hx hy
      ext Y
      by_cases hY : Y ∈ A
      · have hnn : x ∉ Y ↔ y ∉ Y := by rw [recovers x hY, recovers y hY, he]
        simpa only [col, mem_filter, hY, true_and, not_not] using not_congr hnn
      · simp [hY]

lemma erase_minimal {A : Finset (Finset ℕ)} (hA : A.Nonempty)
    (hU : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∃ X ∈ A, A.erase X ≠ {∅} ∧ (∀ Y ∈ A.erase X, ∀ Z ∈ A.erase X, Y ∪ Z ∈ A.erase X) := by
  obtain ⟨X, hX, hmin⟩ := exists_min_image A Finset.card hA
  refine ⟨X, hX, ?_, ?_⟩
  · intro h
    have hm : ∅ ∈ A.erase X := by simp [h]
    have hX0 : X = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hmin ∅ (mem_erase.mp hm).2))
    exact (mem_erase.mp hm).1 hX0.symm
  · intro Y hY Z hZ
    obtain ⟨hne, hYA⟩ := mem_erase.mp hY
    refine mem_erase.mpr ⟨?_, hU _ hYA _ (mem_erase.mp hZ).2⟩
    intro he
    have hsub : Y ⊆ X := he ▸ subset_union_left
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    exact (not_lt_of_ge (hmin _ hYA)) hlt

lemma frankl (h1 : H1) (h2 : H2) (n : ℕ) :
    ∀ A : Finset (Finset ℕ), A.card = n → A ≠ {∅} →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
      ∃ x, A.card ≤ 2 * (A.filter (fun X => x ∈ X)).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hne hU
    by_cases hem : A = ∅
    · exact ⟨0, by simp [hem]⟩
    have hA : ∃ X ∈ A, X.Nonempty := by
      by_contra! h
      apply hne
      apply (nonempty_iff_ne_empty.mpr hem).subset_singleton_iff.mp
      intro X hX
      exact mem_singleton.mpr (h X hX)
    obtain ⟨B, hcard, hB, hBU, hsep, hfreq⟩ := compress hU hA
    suffices hb : ∃ x, B.card ≤ 2 * (B.filter (fun X => x ∈ X)).card by
      obtain ⟨x, hx⟩ := hb
      exact ⟨x, by rw [← hcard]; exact hx.trans (Nat.mul_le_mul_left 2 (hfreq x))⟩
    rcases Nat.even_or_odd B.card with heven | hodd
    · obtain ⟨X, hX, hne', hBU'⟩ := erase_minimal (by rcases hB with ⟨Y, hY, _⟩; exact ⟨Y, hY⟩) hBU
      have hlt : (B.erase X).card < n := (card_erase_lt_of_mem hX).trans_le (hcard.trans hn).le
      obtain ⟨x, hx⟩ := ih (B.erase X).card hlt (B.erase X) rfl hne' hBU'
      have hf := card_le_card (filter_subset_filter (fun Y : Finset ℕ => x ∈ Y) (erase_subset X B))
      have hc := card_erase_add_one hX
      obtain ⟨j, hj⟩ := heven
      exact ⟨x, by omega⟩
    · by_cases hd : 2 * (B.sup id).card < B.card
      · by_cases hs : ∃ X ∈ B, X.Nonempty ∧ X.card ≤ 4
        · exact h1 B hBU hsep hodd hd hs
        · push Not at hs
          exact h2 B hBU hsep hodd hd hB (fun X hX hXne => hs X hX hXne)
      · obtain ⟨x, hx⟩ := ground_bound hBU hsep hB
        exact ⟨x, by omega⟩

theorem main : H1 → H2 → type_of% @Constant6a.c6a_eq_half := by
  intro h1 h2
  let bounds : Set ℝ := {c | ∀ A : Finset (Finset ℕ), A ≠ {∅} →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * A.card ≤ (A.filter (fun X => i ∈ X)).card}
  have hub : (1 / 2 : ℝ) ∈ upperBounds bounds := by
    intro c hc
    obtain ⟨i, hi⟩ := hc {∅, {0}} (by decide) (by decide)
    by_cases h : i = 0 <;> simp [Finset.filter_insert, Finset.filter_singleton, h] at hi <;> linarith
  have hhalf : (1 / 2 : ℝ) ∈ bounds := by
    intro A hne hU
    obtain ⟨x, hx⟩ := frankl h1 h2 A.card A rfl hne hU
    have hr : (A.card : ℝ) ≤ 2 * (A.filter (fun X => x ∈ X)).card := by exact_mod_cast hx
    exact ⟨x, by linarith⟩
  change sSup bounds = 1 / 2
  exact le_antisymm (csSup_le ⟨_, hhalf⟩ hub) (le_csSup ⟨_, hub⟩ hhalf)

end OMA.R_Constant6a_c6a_eq_half_R2
