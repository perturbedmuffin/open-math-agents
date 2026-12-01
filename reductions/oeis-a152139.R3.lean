import OMAStatements.S_oeis_a152139

/-!
# OEIS A152139: Guibas–Odlyzko and cross-correlation dichotomy reduction

Decomposes Leopardi's conjecture `OMA.S_oeis_a152139.main` (`b m q = b m 4` for `m ≥ 1`, `q > 4`)
into Guibas–Odlyzko's binary autocorrelation theorem plus the one-sided and two-sided
cross-correlation cases with the arbitrary alphabet size `q` eliminated down to `2 * m`:

* `H1` (Guibas–Odlyzko 1981): every single-word autocorrelation `cor X X` of a word
  `X : Fin m → Fin (2 * m)` (`m ≥ 1`) is realized by a binary word `X' : Fin m → Fin 2`.
* `H2` (one-sided cross-correlation): every distinct pair `X, Y : Fin m → Fin (2 * m)` (`m ≥ 1`)
  with `cor X Y = fun _ => false` and `∃ i, cor Y X i = true` admits a 4-letter realization.
* `H3` (two-sided cross-correlation): every distinct pair `X, Y : Fin m → Fin (2 * m)` (`m ≥ 1`)
  with `(∃ i, cor X Y i = true) ∧ (∃ i, cor Y X i = true)` admits a 4-letter realization.

`main` proves directly:
1. Injective letter maps preserve `cor`, `corMat`, and distinctness, giving `attained m 4 ⊆ attained m q`.
2. Every `q`-ary pair `(X, Y)` of length `m` compresses injectively into `Fin (2 * m)` with the
   exact same `corMat`.
3. When both `cor X Y` and `cor Y X` are identically `false`, `H1` on `X` (in `{0, 1} ⊂ Fin 4`)
   and `H1` on `Y` (in `{2, 3} ⊂ Fin 4`) immediately yields a 4-letter realization.
4. When `cor X Y` is non-false and `cor Y X` is identically `false`, swapping `(X, Y)` reduces to
   `H2`.
5. Distinctness `X' ≠ Y'` follows from `cor X' Y' ⟨0, _⟩ = false`, yielding `attained m q = attained m 4`
   and hence `b m q = b m 4`.
-/

-- Reduction oeis-a152139.R3 of A152139: Correlation classes of pairs of different words.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a152139_R3

open OMA.S_oeis_a152139

/-- Guibas–Odlyzko (1981): every autocorrelation of a word of length `m ≥ 1` over `Fin (2 * m)` is
realized over a binary alphabet `Fin 2`. -/
def H1 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (X : Fin m → Fin (2 * m)),
    ∃ X' : Fin m → Fin 2, cor X' X' = cor X X

/-- One-sided cross-correlation case over `Fin (2 * m)`: if `X ≠ Y`, `cor X Y` is identically
`false`, and `cor Y X` has a `true` entry, then `corMat X Y` is realized over `Fin 4`. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (X Y : Fin m → Fin (2 * m)),
    X ≠ Y →
    cor X Y = (fun _ => false) →
    (∃ i : Fin m, cor Y X i = true) →
    ∃ X' Y' : Fin m → Fin 4, corMat X' Y' = corMat X Y

/-- Two-sided cross-correlation case over `Fin (2 * m)`: if `X ≠ Y` and both `cor X Y` and
`cor Y X` have a `true` entry, then `corMat X Y` is realized over `Fin 4`. -/
def H3 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (X Y : Fin m → Fin (2 * m)),
    X ≠ Y →
    (∃ i : Fin m, cor X Y i = true) →
    (∃ i : Fin m, cor Y X i = true) →
    ∃ X' Y' : Fin m → Fin 4, corMat X' Y' = corMat X Y

lemma cor_comp_injective {m q₁ q₂ : ℕ} {f : Fin q₁ → Fin q₂} (hf : Function.Injective f)
    (X Y : Fin m → Fin q₁) :
    cor (f ∘ X) (f ∘ Y) = cor X Y := by
  funext i
  simp only [cor, Function.comp_apply, hf.eq_iff]

lemma corMat_comp_injective {m q₁ q₂ : ℕ} {f : Fin q₁ → Fin q₂} (hf : Function.Injective f)
    (X Y : Fin m → Fin q₁) :
    corMat (f ∘ X) (f ∘ Y) = corMat X Y := by
  simp only [corMat, cor_comp_injective hf]

lemma ne_of_cor_zero_eq_false {m q : ℕ} (hm : 1 ≤ m) {X Y : Fin m → Fin q}
    (h0 : cor X Y ⟨0, by omega⟩ = false) : X ≠ Y := by
  intro hXY
  subst hXY
  have htrue : cor X X ⟨0, by omega⟩ = true := by
    simp only [cor, decide_eq_true_eq, zero_add]
    intro j k hk
    have : k = j := Fin.ext hk
    rw [this]
  rw [htrue] at h0
  exact Bool.noConfusion h0

lemma cor_zero_eq_false_of_ne {m q : ℕ} (hm : 1 ≤ m) {X Y : Fin m → Fin q}
    (hne : X ≠ Y) : cor X Y ⟨0, by omega⟩ = false := by
  rw [cor, decide_eq_false_iff_not]
  intro hall
  apply hne
  funext j
  exact hall j j (by simp)

lemma compress_to_two_mul {m q : ℕ} (X Y : Fin m → Fin q) :
    ∃ X₀ Y₀ : Fin m → Fin (2 * m),
      corMat X₀ Y₀ = corMat X Y ∧ (X ≠ Y → X₀ ≠ Y₀) := by
  let S : Finset (Fin q) := Finset.univ.image X ∪ Finset.univ.image Y
  have hcard : S.card ≤ 2 * m := by
    calc
      S.card ≤ (Finset.univ.image X).card + (Finset.univ.image Y).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * m := by simp [two_mul]
  let e : S ≃ Fin S.card := S.equivFin
  let toFin : S → Fin (2 * m) := fun a => Fin.castLE hcard (e a)
  have htoFin_inj : Function.Injective toFin :=
    (Fin.castLE_injective hcard).comp e.injective
  have hX_mem : ∀ i : Fin m, X i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ i))
  have hY_mem : ∀ i : Fin m, Y i ∈ S := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem Y (Finset.mem_univ i))
  let X₀ : Fin m → Fin (2 * m) := fun i => toFin ⟨X i, hX_mem i⟩
  let Y₀ : Fin m → Fin (2 * m) := fun i => toFin ⟨Y i, hY_mem i⟩
  refine ⟨X₀, Y₀, ?_, ?_⟩
  · have hcor_eq : ∀ (A B : Fin m → Fin q) (hA : ∀ i, A i ∈ S) (hB : ∀ i, B i ∈ S),
        cor (fun i => toFin ⟨A i, hA i⟩) (fun i => toFin ⟨B i, hB i⟩) = cor A B := by
      intro A B hA hB
      funext i
      simp only [cor, htoFin_inj.eq_iff, Subtype.mk.injEq]
    simp only [corMat, X₀, Y₀, hcor_eq]
  · intro hne heq
    apply hne
    funext i
    have hi : X₀ i = Y₀ i := congrFun heq i
    have hsub : (⟨X i, hX_mem i⟩ : S) = ⟨Y i, hY_mem i⟩ := htoFin_inj hi
    exact congrArg Subtype.val hsub

lemma cor_disjoint_range {m q : ℕ} (hm : 1 ≤ m) {X Y : Fin m → Fin q}
    (hdisj : ∀ a b : Fin m, X a ≠ Y b) :
    cor X Y = (fun _ => false) := by
  funext i
  rw [cor, decide_eq_false_iff_not]
  intro hall
  exact hdisj i ⟨0, by omega⟩ (hall ⟨0, by omega⟩ i (by simp))

lemma swap_corMat {m q₁ q₂ : ℕ} {X Y : Fin m → Fin q₁} {X' Y' : Fin m → Fin q₂}
    (h : corMat Y' X' = corMat Y X) : corMat X' Y' = corMat X Y := by
  simp only [corMat, Prod.mk.injEq] at h ⊢
  exact ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩

lemma bool_fun_eq_false_or_exists_true {m : ℕ} (f : Fin m → Bool) :
    f = (fun _ => false) ∨ ∃ i : Fin m, f i = true := by
  by_cases hex : ∃ i : Fin m, f i = true
  · exact Or.inr hex
  · left
    funext i
    cases hfi : f i with
    | false => rfl
    | true => exact absurd ⟨i, hfi⟩ hex

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a152139.main := by
  intro h1 h2 h3 m q hm hq
  have hsub : attained m 4 ⊆ attained m q := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨⟨X, Y⟩, hXY, rfl⟩
    have hne : X ≠ Y := (Finset.mem_filter.mp hXY).2
    let emb : Fin 4 → Fin q := Fin.castLE (by omega)
    have hemb : Function.Injective emb := Fin.castLE_injective (by omega)
    refine Finset.mem_image.mpr ⟨(emb ∘ X, emb ∘ Y), ?_, corMat_comp_injective hemb X Y⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    apply hne
    funext i
    exact hemb (congrFun heq i)
  have hsup : attained m q ⊆ attained m 4 := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨⟨X, Y⟩, hXY, rfl⟩
    have hne : X ≠ Y := (Finset.mem_filter.mp hXY).2
    rcases compress_to_two_mul X Y with ⟨X₀, Y₀, hmat₀, hne_imp⟩
    have hne₀ : X₀ ≠ Y₀ := hne_imp hne
    have h4 : ∃ X' Y' : Fin m → Fin 4, corMat X' Y' = corMat X₀ Y₀ := by
      rcases bool_fun_eq_false_or_exists_true (cor X₀ Y₀) with hXYf | hXYt
      · rcases bool_fun_eq_false_or_exists_true (cor Y₀ X₀) with hYXf | hYXt
        · rcases h1 m hm X₀ with ⟨X₂, hX₂⟩
          rcases h1 m hm Y₀ with ⟨Y₂, hY₂⟩
          let lo : Fin 2 → Fin 4 := fun a => ⟨a.val, by omega⟩
          let hi : Fin 2 → Fin 4 := fun a => ⟨a.val + 2, by omega⟩
          have hlo_inj : Function.Injective lo := by
            intro a b h
            exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h)
          have hhi_inj : Function.Injective hi := by
            intro a b h
            have hv : a.val + 2 = b.val + 2 := congrArg Fin.val h
            exact Fin.ext (by omega)
          refine ⟨lo ∘ X₂, hi ∘ Y₂, ?_⟩
          have hdisj₁ : ∀ a b : Fin m, (lo ∘ X₂) a ≠ (hi ∘ Y₂) b := by
            intro a b h
            have hv : (X₂ a).val = (Y₂ b).val + 2 := congrArg Fin.val h
            omega
          have hdisj₂ : ∀ a b : Fin m, (hi ∘ Y₂) a ≠ (lo ∘ X₂) b := fun a b h =>
            hdisj₁ b a h.symm
          simp only [corMat, cor_comp_injective hlo_inj, cor_comp_injective hhi_inj, hX₂, hY₂,
            cor_disjoint_range hm hdisj₁, cor_disjoint_range hm hdisj₂, hXYf, hYXf]
        · exact h2 m hm X₀ Y₀ hne₀ hXYf hYXt
      · rcases bool_fun_eq_false_or_exists_true (cor Y₀ X₀) with hYXf | hYXt
        · rcases h2 m hm Y₀ X₀ hne₀.symm hYXf hXYt with ⟨Y', X', hswap⟩
          exact ⟨X', Y', swap_corMat hswap⟩
        · exact h3 m hm X₀ Y₀ hne₀ hXYt hYXt
    rcases h4 with ⟨X', Y', hmat'⟩
    have hmat_eq : corMat X' Y' = corMat X Y := hmat'.trans hmat₀
    have h0' : cor X' Y' ⟨0, by omega⟩ = false := by
      have hcor_eq : cor X' Y' = cor X Y := by
        simp only [corMat, Prod.mk.injEq] at hmat_eq
        exact hmat_eq.2.1
      rw [hcor_eq]
      exact cor_zero_eq_false_of_ne hm hne
    have hne' : X' ≠ Y' := ne_of_cor_zero_eq_false hm h0'
    exact Finset.mem_image.mpr
      ⟨(X', Y'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩, hmat_eq⟩
  have hatt : attained m q = attained m 4 := Finset.Subset.antisymm hsup hsub
  unfold b
  rw [hatt]

end OMA.R_oeis_a152139_R3
