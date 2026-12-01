import OMAStatements.S_oeis_a366833

-- A positive prime-counting fiber contains one prime. Three further prime powers would contain
-- either two squares or two nonsquares. Each hypothesis supplies a prime in one of these cases.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a366833_R1

/-- A prime separates the extremes of three distinct proper prime powers with two squares. -/
def H1 : Prop :=
  ∀ a b c : ℕ, a ≠ b → a ≠ c → b ≠ c →
    (IsPrimePow a ∧ ¬ a.Prime) → (IsPrimePow b ∧ ¬ b.Prime) → (IsPrimePow c ∧ ¬ c.Prime) →
    IsSquare a → IsSquare b →
      ∃ p : ℕ, p.Prime ∧ min a (min b c) < p ∧ p < max a (max b c)

/-- A prime separates the extremes of three distinct proper prime powers with two nonsquares. -/
def H2 : Prop :=
  ∀ a b c : ℕ, a ≠ b → a ≠ c → b ≠ c →
    (IsPrimePow a ∧ ¬ a.Prime) → (IsPrimePow b ∧ ¬ b.Prime) → (IsPrimePow c ∧ ¬ c.Prime) →
    ¬ IsSquare a → ¬ IsSquare b →
      ∃ p : ℕ, p.Prime ∧ min a (min b c) < p ∧ p < max a (max b c)

private lemma count_at_prime {p : ℕ} (hp : p.Prime) :
    p.primeCounting = p.primeCounting' + 1 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]

private lemma count_at_nth (n : ℕ) : (Nat.nth Nat.Prime n).primeCounting = n + 1 := by
  rw [count_at_prime (Nat.prime_nth_prime n), Nat.primeCounting'_nth_eq]

private lemma count_lt_at_prime {a p : ℕ} (hlt : a < p) (hp : p.Prime) :
    a.primeCounting < p.primeCounting := by
  rw [Nat.primeCounting_eq_primeCounting'_succ a, count_at_prime hp]
  apply Nat.lt_succ_of_le
  exact Nat.monotone_primeCounting' (Nat.succ_le_of_lt hlt)

private lemma prime_conflicts_with_counts {a b c p n : ℕ} (ha : a.primeCounting = n)
    (hb : b.primeCounting = n) (hc : c.primeCounting = n) (hp : p.Prime)
    (hmin : min a (min b c) < p) (hmax : p < max a (max b c)) : False := by
  have hlo := count_lt_at_prime hmin hp
  have hhi := Nat.monotone_primeCounting hmax.le
  simp only [Nat.monotone_primeCounting.map_min, ha, hb, hc, min_self] at hlo
  simp only [Nat.monotone_primeCounting.map_max, ha, hb, hc, max_self] at hhi
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366833.main := by
  classical
  intro squares nonsquares n hn
  let S : Set ℕ := {q | IsPrimePow q ∧ q.primeCounting = n}
  let p := Nat.nth Nat.Prime (n - 1)
  let T := S \ {p}
  have hp : p.Prime := Nat.prime_nth_prime _
  have hpn : p.primeCounting = n := by
    dsimp [p]
    rw [count_at_nth, Nat.sub_add_cancel (by omega)]
  have hpS : p ∈ S := ⟨hp.isPrimePow, hpn⟩
  have hfin : S.Finite := by
    apply (Set.finite_Iio (Nat.nth Nat.Prime n)).subset
    intro q hq
    change q < Nat.nth Nat.Prime n
    by_contra! hle
    have hqCount : q.primeCounting = n := hq.2
    have hcount := Nat.monotone_primeCounting hle
    rw [count_at_nth, hqCount] at hcount
    omega
  have proper {q : ℕ} (hq : q ∈ T) : IsPrimePow q ∧ ¬ q.Prime := by
    refine ⟨hq.1.1, ?_⟩
    intro hqprime
    have hqcount : q.primeCounting = n := hq.1.2
    have hne : q ≠ p := fun heq => hq.2 (Set.mem_singleton_iff.mpr heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (count_lt_at_prime hlt hp).ne (hqcount.trans hpn.symm)
    · exact (count_lt_at_prime hgt hqprime).ne (hpn.trans hqcount.symm)
  have hsmall : T.ncard ≤ 2 := by
    by_contra! hlarge
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hfin.sdiff).mp hlarge
    have impossible {x y z : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
        (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hpair : IsSquare x ↔ IsSquare y) : False := by
      have hex : ∃ r : ℕ, r.Prime ∧ min x (min y z) < r ∧ r < max x (max y z) := by
        by_cases hs : IsSquare x
        · exact squares _ _ _ hxy hxz hyz (proper hx) (proper hy) (proper hz) hs (hpair.mp hs)
        · exact nonsquares _ _ _ hxy hxz hyz (proper hx) (proper hy) (proper hz) hs
            (fun hs' => hs (hpair.mpr hs'))
      obtain ⟨r, hr, hlo, hhi⟩ := hex
      exact prime_conflicts_with_counts hx.1.2 hy.1.2 hz.1.2 hr hlo hhi
    have hpair : (IsSquare a ↔ IsSquare b) ∨ (IsSquare a ↔ IsSquare c) ∨
        (IsSquare b ↔ IsSquare c) := by tauto
    rcases hpair with h | h | h
    · exact impossible ha hb hc hab hac hbc h
    · exact impossible ha hc hb hac hab hbc.symm h
    · exact impossible hb hc ha hbc hab.symm hac.symm h
  have hcard : T.ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one hpS hfin
  have hcases : S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 := by omega
  change S.ncard ∈ ({1, 2, 3} : Finset ℕ)
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hcases

end OMA.R_oeis_a366833_R1
