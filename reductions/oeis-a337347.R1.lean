import OMAStatements.S_oeis_a337347

-- Reduction oeis-a337347.R1 of A337347: a(n) = a(n-2) + a(n-1) if that sum is prime. Otherwise, a(n) = a(n-2) + a(n-1) + prime(m-1) + prime(m-2) + ... + prime(s), where a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The construction stops exactly when, at some state (x, y) = (a(n-2), a(n-1)), none of the
-- pi(x) + 1 candidate sums x + y + prime(m-1) + ... + prime(m-j) is prime.  So "the sequence is
-- infinite" is a statement about the pairs (x, y) that the recursion can actually reach, and the
-- work in `main` is to pin those pairs down by an invariant that the step preserves.
--
-- The invariant is: x, y are primes with 1741 <= x < y and 2y <= x^2 + 5x + 2.  The growth half
-- is what makes it an invariant: a new term is x + y + (a partial sum of distinct addends, each
-- at most x), so it is at most x + y + sum(addends x), and H2 bounds that sum by x(x+1)/2.  With
-- x < y this gives 2z <= y^2 + 3y - 2, which is again of the invariant's shape with (y, z) in
-- place of (x, y).  The base of the induction, state 11 = (a(10), a(11)) = (1741, 5851), is
-- checked by the kernel, and `state (n+1) = none` whenever `state n = none` pushes the result
-- back down to every earlier index.
--
-- H1 is the open core: for every pair of primes 1741 <= x < y with 2y <= x^2 + 5x + 2, at least
-- one of the candidate sums is prime.  This is a prime-existence statement with roughly
-- pi(x)/2 >= x/(4 log x) admissible candidates below x^2, so it is heuristically safe (the
-- expected number of exceptional y for a given x decays like x^2 * exp(-c * x / log^2 x), and a
-- sieve over every prime y <= x^2 finds no exception already for x = 1741, ..., 2311, while
-- x = 1009 still has four), but no case of it is provable by current technology.
--
-- H2 is the counting bound on the addends, which is provable: `addends x` is a duplicate-free
-- list of numbers in [1, x] (the value 1 together with primes below x), so its sum is at most
-- 1 + 2 + ... + x.  H3 is the finite prefix: the eleven steps that take (1, 1) to (1741, 5851),
-- which is a computation rather than a theorem (a plain `decide +kernel` does not fit in memory,
-- because the instance behind `decide (Nat.Prime t)` walks every m < t, so the primality
-- decisions on the four-digit candidates have to come from `norm_num` instead).

namespace OMA.R_oeis_a337347_R1

open OMA.S_oeis_a337347

private lemma take_sum_le (l : List ℕ) (j : ℕ) : (l.take j).sum ≤ l.sum := by
  induction j generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons b t => simpa using Nat.add_le_add_left (ih t) b

/-- The invariant the recursion keeps once it has passed `a(10) = 1741`. -/
private def Inv (x y : ℕ) : Prop :=
  x.Prime ∧ y.Prime ∧ 1741 ≤ x ∧ x < y ∧ 2 * y ≤ x * x + 5 * x + 2

private lemma step
    (h1 : ∀ x y : ℕ, x.Prime → y.Prime → 1741 ≤ x → x < y → 2 * y ≤ x * x + 5 * x + 2 →
      ∃ j ≤ (addends x).length, Nat.Prime (x + y + ((addends x).take j).sum))
    (h2 : ∀ x : ℕ, 2 * (addends x).sum ≤ x * x + x)
    {x y : ℕ} (h : Inv x y) : ∃ z, next x y = some z ∧ Inv y z := by
  obtain ⟨hx, hy, hb, hxy, hgr⟩ := h
  obtain ⟨j, hj, hjp⟩ := h1 x y hx hy hb hxy hgr
  have hmem : x + y + ((addends x).take j).sum ∈ candidates x y :=
    List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩
  have hsome : (next x y).isSome := by
    rw [next]
    exact List.find?_isSome.2 ⟨_, hmem, by simpa using hjp⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  have hfind : (candidates x y).find? (fun t => decide (Nat.Prime t)) = some z := hz
  have hzp : Nat.Prime z := by simpa using List.find?_some hfind
  have hzmem : z ∈ candidates x y := List.mem_of_find?_eq_some hfind
  obtain ⟨k, -, hkz⟩ := List.mem_map.1 hzmem
  have hzval : z = x + y + ((addends x).take k).sum := hkz.symm
  have hsum : ((addends x).take k).sum ≤ (addends x).sum := take_sum_le _ _
  have hsq : x * x ≤ y * y := Nat.mul_le_mul hxy.le hxy.le
  refine ⟨z, hz, hy, hzp, by omega, by omega, ?_⟩
  calc 2 * z = 2 * x + 2 * y + 2 * ((addends x).take k).sum := by rw [hzval]; ring
    _ ≤ 2 * x + 2 * y + 2 * (addends x).sum :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsum) _
    _ ≤ 2 * x + 2 * y + (x * x + x) := Nat.add_le_add_left (h2 x) _
    _ ≤ y * y + 5 * y + 2 := by linarith

private lemma state_inv
    (h1 : ∀ x y : ℕ, x.Prime → y.Prime → 1741 ≤ x → x < y → 2 * y ≤ x * x + 5 * x + 2 →
      ∃ j ≤ (addends x).length, Nat.Prime (x + y + ((addends x).take j).sum))
    (h2 : ∀ x : ℕ, 2 * (addends x).sum ≤ x * x + x)
    (h3 : state 11 = some (1741, 5851)) :
    ∀ n : ℕ, ∃ x y, state (n + 11) = some (x, y) ∧ Inv x y := by
  intro n
  induction n with
  | zero =>
    exact ⟨1741, 5851, h3,
      by norm_num, by norm_num, le_refl _, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨x, y, hs, hinv⟩ := ih
    obtain ⟨z, hnext, hinv'⟩ := step h1 h2 hinv
    refine ⟨y, z, ?_, hinv'⟩
    have e : k + 1 + 11 = (k + 11) + 1 := by omega
    rw [e, state, hs]
    simp [hnext]

private lemma state_none_add {n : ℕ} (h : state n = none) : ∀ k, state (n + k) = none := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : n + (k + 1) = (n + k) + 1 := by omega
    rw [e, state, ih]
    rfl

def H1 : Prop :=
  ∀ x y : ℕ, x.Prime → y.Prime → 1741 ≤ x → x < y → 2 * y ≤ x * x + 5 * x + 2 →
    ∃ j ≤ (addends x).length, Nat.Prime (x + y + ((addends x).take j).sum)

def H2 : Prop := ∀ x : ℕ, 2 * (addends x).sum ≤ x * x + x

def H3 : Prop := state 11 = some (1741, 5851)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a337347.main := by
  intro h1 h2 h3 n
  have hn : state n ≠ none := by
    intro hnone
    obtain ⟨x, y, hs, -⟩ := state_inv h1 h2 h3 n
    rw [state_none_add hnone 11] at hs
    simp at hs
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hn
  exact ⟨p.2, by simp [a, hp]⟩

end OMA.R_oeis_a337347_R1
