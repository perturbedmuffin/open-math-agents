import OMAStatements.S_wpc_frame_stewart_conjecture

-- Reduction wpc-frame-stewart-conjecture.R1 of Frame–Stewart conjecture for five or more pegs
-- Credit: @perturbedmuffin

namespace OMA.R_wpc_frame_stewart_conjecture_R1

open OMA.S_wpc_frame_stewart_conjecture

/-- The recursive algorithm constructs a transfer of the prescribed length. -/
def H1 : Prop :=
  ∀ (p n : ℕ) (hp : 5 ≤ p),
    ReachIn (fun _ : Fin n => (⟨0, by omega⟩ : Fin p))
      (fun _ : Fin n => (⟨p - 1, by omega⟩ : Fin p)) (fs p n)

/-- Moving the largest disc away from a corner takes at least half of the proposed transfer cost,
rounded up after accounting for the move of the largest disc itself. -/
def H2 : Prop :=
  ∀ (p n m : ℕ), 5 ≤ p → ∀ (a : Fin p) (c : Fin (n + 1) → Fin p),
    c (Fin.last n) ≠ a → ReachIn (fun _ => a) c m → fs p (n + 1) ≤ 2 * m - 1

lemma move_reverse {p n : ℕ} {c c' : Fin n → Fin p} (h : Move c c') : Move c' c := by
  obtain ⟨d, b, hb, rfl, hclear⟩ := h
  refine ⟨d, c d, ?_, ?_, ?_⟩
  · simpa using hb.symm
  · simp
  · intro e he
    simpa [Function.update_of_ne (ne_of_lt he), and_comm] using hclear e he

lemma lower_of_halves (leave : H2) {p n m : ℕ} (hp : 5 ≤ p)
    {a b : Fin p} (hab : a ≠ b)
    (path : ReachIn (fun _ : Fin (n + 1) => a) (fun _ => b) m) :
    fs p (n + 1) ≤ m := by
  obtain ⟨l, hlen, hhead, hlast, hchain⟩ := path
  let half := m / 2
  have hhalf : half < l.length := by dsimp [half]; omega
  let mid := l[half]
  have hAt : l[half]? = some mid := List.getElem?_eq_getElem hhalf
  by_cases hmid : mid (Fin.last n) = a
  · have hmidB : mid (Fin.last n) ≠ b := hmid.trans_ne hab
    have back : ReachIn (fun _ => b) mid (m - half) := by
      refine ⟨(l.drop half).reverse, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_reverse, List.length_drop]; omega
      · simp [List.getLast?_drop, not_le.mpr hhalf, hlast]
      · simpa only [List.getLast?_reverse, List.head?_drop] using hAt
      · exact List.isChain_reverse.mpr ((hchain.drop half).imp fun _ _ h => move_reverse h)
    have hbound := leave p n (m - half) hp b mid hmidB back
    dsimp [half] at hbound
    omega
  · have front : ReachIn (fun _ => a) mid half := by
      refine ⟨l.take (half + 1), List.length_take_of_le (by omega), ?_, ?_, hchain.take _⟩
      · simp [List.head?_take, hhead]
      · simp [List.getLast?_take, hAt]
    have hbound := leave p n half hp a mid hmid front
    dsimp [half] at hbound
    omega

theorem main : H1 → H2 → type_of% @OMA.S_wpc_frame_stewart_conjecture.main := by
  intro build leave p hp n
  let costs : Set ℕ := {m | ∃ (h : 0 < p),
    ReachIn (fun _ : Fin n => (⟨0, h⟩ : Fin p))
      (fun _ : Fin n => (⟨p - 1, by omega⟩ : Fin p)) m}
  change sInf costs = fs p n
  have hcost : fs p n ∈ costs := ⟨by omega, build p n hp⟩
  refine le_antisymm (Nat.sInf_le hcost) ?_
  cases n with
  | zero =>
      have hzero : fs p 0 = 0 := by
        have hp' : p = (p - 4) + 4 := by omega
        rw [hp', fs]
        simp
      exact hzero.symm ▸ Nat.zero_le _
  | succ n =>
      obtain ⟨h, path⟩ : sInf costs ∈ costs := Nat.sInf_mem ⟨_, hcost⟩
      apply lower_of_halves leave hp _ path
      intro hsame
      have : 0 = p - 1 := congrArg Fin.val hsame
      omega

end OMA.R_wpc_frame_stewart_conjecture_R1
