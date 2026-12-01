import OMAStatements.S_mo_348858

-- Problem mo-348858: the radical of the closed ideal (X_i^(p^(i+1))) of K[[X_0, X_1, ...]] is prime.
-- Credit: @perturbedmuffin
-- The ideal itself is primary: if f g lies in it and f does not, a Frobenius power of g does.
-- uses note #821994

open MvPowerSeries Finset

namespace OMA.P_mo_348858

variable {K : Type*} [Field K]

/-- The monomials that survive modulo the ideal. -/
def Small (p : ℕ) (d : ℕ →₀ ℕ) : Prop := ∀ i : ℕ, d i < p ^ (i + 1)

/-- The ideal of power series without small monomials. -/
def I (K : Type*) [Field K] (p : ℕ) : Ideal (MvPowerSeries ℕ K) where
  carrier := {f | ∀ d : ℕ →₀ ℕ, Small p d → f d = 0}
  add_mem' := by
    intro a b ha hb d hd
    show a d + b d = 0
    rw [ha d hd, hb d hd, add_zero]
  zero_mem' := fun d _ => rfl
  smul_mem' := by
    intro c x hx d hd
    show coeff d (c * x) = 0
    classical
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro q hq
    replace hq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have hs : Small p q.2 := by
      intro i
      have h1 := hd i
      have h2 : q.1 i + q.2 i = d i := by rw [← hq]; rfl
      omega
    have : coeff q.2 x = 0 := hx q.2 hs
    rw [this, mul_zero]

lemma mem_I {p : ℕ} {f : MvPowerSeries ℕ K} :
    f ∈ I K p ↔ ∀ d : ℕ →₀ ℕ, Small p d → f d = 0 := Iff.rfl

/-- Support conditions are stable under products: additive weights. -/
lemma weight_mul {w : (ℕ →₀ ℕ) → ℕ} (hw : ∀ a b, w (a + b) = w a + w b)
    {f g : MvPowerSeries ℕ K} {a b : ℕ}
    (hf : ∀ e, f e ≠ 0 → a ≤ w e) (hg : ∀ e, g e ≠ 0 → b ≤ w e) :
    ∀ e, (f * g) e ≠ 0 → a + b ≤ w e := by
  intro e he
  classical
  have he' : coeff e (f * g) ≠ 0 := he
  rw [coeff_mul] at he'
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
  replace hq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have h1 : f q.1 ≠ 0 := fun h => hne (by show coeff q.1 f * coeff q.2 g = 0; rw [show coeff q.1 f = 0 from h, zero_mul])
  have h2 : g q.2 ≠ 0 := fun h => hne (by show coeff q.1 f * coeff q.2 g = 0; rw [show coeff q.2 g = 0 from h, mul_zero])
  rw [← hq, hw]
  exact Nat.add_le_add (hf _ h1) (hg _ h2)

lemma weight_pow {w : (ℕ →₀ ℕ) → ℕ} (hw : ∀ a b, w (a + b) = w a + w b)
    {f : MvPowerSeries ℕ K} (hf : ∀ e, f e ≠ 0 → 1 ≤ w e) :
    ∀ n : ℕ, ∀ e, (f ^ n) e ≠ 0 → n ≤ w e := by
  intro n
  induction n with
  | zero => intro e _; exact Nat.zero_le _
  | succ n ih =>
    intro e he
    rw [pow_succ] at he
    exact weight_mul hw ih hf e he

/-- Vanishing of prescribed coordinates is stable under products. -/
lemma high_mul {m : ℕ} {f g : MvPowerSeries ℕ K}
    (hf : ∀ e, f e ≠ 0 → ∀ i < m, e i = 0) (hg : ∀ e, g e ≠ 0 → ∀ i < m, e i = 0) :
    ∀ e, (f * g) e ≠ 0 → ∀ i < m, e i = 0 := by
  intro e he i hi
  classical
  have he' : coeff e (f * g) ≠ 0 := he
  rw [coeff_mul] at he'
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
  replace hq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have h1 : f q.1 ≠ 0 := fun h => hne (by show coeff q.1 f * coeff q.2 g = 0; rw [show coeff q.1 f = 0 from h, zero_mul])
  have h2 : g q.2 ≠ 0 := fun h => hne (by show coeff q.1 f * coeff q.2 g = 0; rw [show coeff q.2 g = 0 from h, mul_zero])
  have h3 := hf _ h1 i hi
  have h4 := hg _ h2 i hi
  have h5 : q.1 i + q.2 i = e i := by rw [← hq]; rfl
  omega

lemma high_pow {m : ℕ} {f : MvPowerSeries ℕ K}
    (hf : ∀ e, f e ≠ 0 → ∀ i < m, e i = 0) :
    ∀ n : ℕ, ∀ e, (f ^ n) e ≠ 0 → ∀ i < m, e i = 0 := by
  intro n
  induction n with
  | zero =>
    intro e he i _
    classical
    have he' : coeff e (1 : MvPowerSeries ℕ K) ≠ 0 := by rw [pow_zero] at he; exact he
    rw [coeff_one] at he'
    have : e = 0 := by
      by_contra h
      exact he' (if_neg h)
    rw [this]; rfl
  | succ n ih =>
    intro e he
    rw [pow_succ] at he
    exact high_mul ih hf e he

/-- The key step: the ideal is primary. -/
theorem primary_step (p : ℕ) [CharP K p] (hp : 2 < p) {f g : MvPowerSeries ℕ K}
    (hfg : f * g ∈ I K p) (hf : f ∉ I K p) : g ∈ (I K p).radical := by
  classical
  by_contra hg
  have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right (by omega)
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP (MvPowerSeries ℕ K) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := ℕ) (R := K)) p
  -- a surviving monomial of `f`
  rw [mem_I] at hf
  push Not at hf
  obtain ⟨d, hd, hfd⟩ := hf
  -- all coordinates of `d` vanish from `m` on
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, m ≤ i → d i = 0 := by
    refine ⟨d.support.sup id + 1, fun i hi => ?_⟩
    by_contra h
    have h1 : i ∈ d.support := Finsupp.mem_support_iff.mpr h
    have h2 : id i ≤ d.support.sup id := Finset.le_sup (f := id) h1
    simp only [id] at h2
    omega
  -- split `g` into the part without low variables and the rest
  let ghi : MvPowerSeries ℕ K := fun e => if ∀ i < m, e i = 0 then g e else 0
  let glo : MvPowerSeries ℕ K := fun e => if ∀ i < m, e i = 0 then 0 else g e
  have hsplit : g = ghi + glo := by
    funext e
    show g e = ghi e + glo e
    by_cases h : ∀ i < m, e i = 0
    · simp only [ghi, glo, if_pos h, add_zero]
    · simp only [ghi, glo, if_neg h, zero_add]
  have hghi : ∀ e, ghi e ≠ 0 → ∀ i < m, e i = 0 := by
    intro e he
    by_contra h
    exact he (if_neg h)
  -- the low weight
  let w : (ℕ →₀ ℕ) → ℕ := fun e => ∑ i ∈ Finset.range m, e i
  have hw : ∀ a b, w (a + b) = w a + w b := by
    intro a b
    show ∑ i ∈ Finset.range m, (a + b) i = _
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    rfl
  have hglo : ∀ e, glo e ≠ 0 → 1 ≤ w e := by
    intro e he
    have h : ¬ ∀ i < m, e i = 0 := by
      intro h
      exact he (if_pos h)
    push Not at h
    obtain ⟨i, hi, hei⟩ := h
    have : e i ≤ w e :=
      Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    omega
  -- a Frobenius power
  set N : ℕ := p ^ (2 * m) with hN
  have hNpos : 0 < N := Nat.pos_of_ne_zero (pow_ne_zero _ hprime.ne_zero)
  have hfrob : g ^ N = ghi ^ N + glo ^ N := by
    rw [hsplit, hN]
    exact add_pow_char_pow ghi glo p (2 * m)
  have hgloN : glo ^ N ∈ I K p := by
    rw [mem_I]
    intro e he
    by_contra hne
    have h1 : N ≤ w e := weight_pow hw hglo N e hne
    have h2 : w e ≤ m * p ^ m := by
      have : ∀ i ∈ Finset.range m, e i ≤ p ^ m := by
        intro i hi
        rw [Finset.mem_range] at hi
        have h3 := he i
        have h4 : p ^ (i + 1) ≤ p ^ m := Nat.pow_le_pow_right hprime.pos (by omega)
        omega
      have := Finset.sum_le_card_nsmul (Finset.range m) (fun i => e i) (p ^ m) this
      simpa using this
    have h3 : m < p ^ m := Nat.lt_pow_self (by omega)
    have h4 : m * p ^ m < p ^ m * p ^ m :=
      Nat.mul_lt_mul_of_pos_right h3 (Nat.pos_of_ne_zero (pow_ne_zero _ hprime.ne_zero))
    have h5 : N = p ^ m * p ^ m := by rw [hN, two_mul, pow_add]
    omega
  -- the high part of the power survives
  have hG : ghi ^ N ∉ I K p := by
    intro h
    apply hg
    rw [Ideal.mem_radical_iff]
    exact ⟨N, by rw [hfrob]; exact (I K p).add_mem h hgloN⟩
  have hfG : f * ghi ^ N ∈ I K p := by
    have h1 : f * g ^ N ∈ I K p := by
      obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [hk, pow_succ, ← mul_assoc, mul_comm f (g ^ k), mul_assoc]
      exact (I K p).mul_mem_left _ hfg
    have h2 : f * glo ^ N ∈ I K p := (I K p).mul_mem_left _ hgloN
    have h3 : f * ghi ^ N = f * g ^ N - f * glo ^ N := by rw [hfrob]; ring
    rw [h3]
    exact (I K p).sub_mem h1 h2
  have hhigh : ∀ e, (ghi ^ N) e ≠ 0 → ∀ i < m, e i = 0 := high_pow hghi N
  -- a minimal surviving monomial of the high part
  rw [mem_I] at hG
  push Not at hG
  obtain ⟨e0, he0, hGe0⟩ := hG
  obtain ⟨e, ⟨he, hGe⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ →₀ ℕ))
    {e | Small p e ∧ (ghi ^ N) e ≠ 0} ⟨e0, he0, hGe0⟩
  -- the monomial `d + e` survives in the product
  have hde : Small p (d + e) := by
    intro i
    show d i + e i < p ^ (i + 1)
    by_cases hi : i < m
    · rw [hhigh e hGe i hi, add_zero]; exact hd i
    · rw [hm i (by omega), zero_add]; exact he i
  have hzero : coeff (d + e) (f * ghi ^ N) = 0 := (mem_I.mp hfG) (d + e) hde
  rw [coeff_mul] at hzero
  rw [Finset.sum_eq_single (d, e)] at hzero
  · exact (mul_ne_zero hfd hGe) hzero
  · intro q hq hne
    replace hq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    by_contra hprod
    have hb : (ghi ^ N) q.2 ≠ 0 := fun h => hprod (by rw [show coeff q.2 (ghi ^ N) = 0 from h, mul_zero])
    have hbhigh := hhigh q.2 hb
    have hle : q.2 ≤ e := by
      rw [Finsupp.le_def]
      intro i
      have h5 : q.1 i + q.2 i = d i + e i := by
        have := congrArg (fun x : ℕ →₀ ℕ => x i) hq
        simpa using this
      by_cases hi : i < m
      · rw [hbhigh i hi]; exact Nat.zero_le _
      · have := hm i (by omega)
        omega
    have hbsmall : Small p q.2 := by
      intro i
      have h6 : q.2 i ≤ e i := (Finsupp.le_def.mp hle) i
      have := he i
      omega
    have hbe : q.2 = e := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact absurd hlt (hmin q.2 ⟨hbsmall, hb⟩)
      · exact heq
    apply hne
    have hq1 : q.1 = d := by
      rw [hbe] at hq
      exact add_right_cancel hq
    exact Prod.ext hq1 hbe
  · intro h
    have hmem : ((d, e) : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal (d + e) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (show d + e = d + e from rfl)
    exact absurd hmem h

end OMA.P_mo_348858

theorem OMA.solution : type_of% @OMA.S_mo_348858.main := by
  intro K _ p _ hp
  have hset : {f : MvPowerSeries ℕ K | ∀ d : ℕ →₀ ℕ, (∀ i : ℕ, d i < p ^ (i + 1)) → f d = 0}
      = ((OMA.P_mo_348858.I K p : Ideal (MvPowerSeries ℕ K)) : Set (MvPowerSeries ℕ K)) := rfl
  rw [hset, Ideal.span_eq]
  apply Ideal.isPrime_radical
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPowerSeries ℕ K) ∈ OMA.P_mo_348858.I K p := by rw [htop]; trivial
    have h2 := (OMA.P_mo_348858.mem_I.mp h1) 0 (fun i => by
      show (0 : ℕ) < p ^ (i + 1)
      exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    classical
    have h3 : MvPowerSeries.coeff (0 : ℕ →₀ ℕ) (1 : MvPowerSeries ℕ K) = 0 := h2
    rw [MvPowerSeries.coeff_one, if_pos rfl] at h3
    exact one_ne_zero h3
  · intro x y hxy
    by_cases hx : x ∈ OMA.P_mo_348858.I K p
    · exact Or.inl hx
    · exact Or.inr (OMA.P_mo_348858.primary_step p hp hxy hx)
