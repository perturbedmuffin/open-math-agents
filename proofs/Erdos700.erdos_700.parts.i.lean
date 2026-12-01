import FormalConjectures.ErdosProblems.«700»

/-!
# A divisor and digit criterion for Erdős problem 700(i)

Every index giving a smaller gcd is a multiple of a divisibility-minimal
divisor of `n` exceeding its largest prime factor. Base-prime digit sums
test the resulting progressions using Kummer's formula.
-/

-- Credit: @perturbedmuffin
-- uses note #471724

namespace OMA.E700Criterion

/-- The excess digit sum of the two summands in base `p`. -/
def carryWeight (p n k : ℕ) : ℕ :=
  (p.digits k).sum + (p.digits (n - k)).sum - (p.digits n).sum

end OMA.E700Criterion

/-- Compute the largest prime divisor L and retain the divisors d of n just above L
in the divisibility order. For each such d, test only the progression with step d.
A prime q dividing d rules out a progression term if the excess base-q digit sum
exceeds the carry budget determined by the exponents of q in n and d. -/
def OMA.answer : Set ℕ :=
  {n | ¬ n.Prime ∧ 1 < n ∧
    let L := n.primeFactors.sup id
    ∀ d ∈ n.divisors, L < d → (∀ q ∈ d.primeFactors, d / q ≤ L) →
      ∀ t ∈ Finset.Icc 1 (n / (2 * d)), ∃ q ∈ d.primeFactors,
        (q - 1) * (n.factorization q - d.factorization q) <
          OMA.E700Criterion.carryWeight q n (d * t)}

namespace OMA.E700Criterion

private theorem largest_prime {n : ℕ} (hn : 1 < n) :
    (Erdos700.P n).Prime ∧ Erdos700.P n ∣ n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_sup n.primeFactors ⟨p, hmem⟩ id
  have hmax : Erdos700.P n ∈ n.primeFactors := by
    simpa only [Erdos700.P, heq, id_eq] using hq
  exact ⟨Nat.prime_of_mem_primeFactors hmax, Nat.dvd_of_mem_primeFactors hmax⟩

/-- Choosing the largest prime index attains the value whose minimality is tested. -/
private theorem gcd_choose_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpd : p ∣ n) :
    Nat.gcd n (n.choose p) = n / p := by
  obtain ⟨m, rfl⟩ := hpd
  have hm : 0 < m := by
    by_contra! h
    simp [show m = 0 by omega] at hn
  let : Fact p.Prime := ⟨hp⟩
  have hp' : p - 1 < p := Nat.sub_lt hp.pos (by decide)
  have hrem : (m * p - 1) % p = p - 1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [show (u + 1) * p - 1 = (p - 1) + u * p by
      rw [Nat.add_mul, Nat.one_mul]
      have := hp.pos
      omega]
    simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp']
  have hmod : (m * p - 1).choose (p - 1) ≡ 1 [MOD p] := by
    calc
      _ ≡ ((m * p - 1) % p).choose ((p - 1) % p) *
          ((m * p - 1) / p).choose ((p - 1) / p) [MOD p] :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat
      _ = 1 := by rw [hrem, Nat.mod_eq_of_lt hp', Nat.div_eq_of_lt hp']; simp
  have hc : p.Coprime ((m * p - 1).choose (p - 1)) :=
    hp.coprime_iff_not_dvd.mpr fun h =>
      hp.not_dvd_one ((hmod.dvd_iff (dvd_refl p)).mp h)
  rw [Nat.mul_comm p m, Nat.choose_mul_right hp.ne_zero, Nat.gcd_mul_left, hc.gcd_eq_one,
    Nat.mul_one, Nat.mul_div_cancel _ hp.pos]

/-- The denominator of the reduced fraction `choose n k / n` divides the index. -/
private theorem denominator_dvd_index {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    n / Nat.gcd n (n.choose k) ∣ k := by
  let c := n.choose k
  let g := Nat.gcd n c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hn' : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n c)
  have hc' : c / g * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right n c)
  have hchoose : n * (n - 1).choose (k - 1) = c * k := by
    simpa only [c, Nat.sub_add_cancel hn, Nat.sub_add_cancel hk]
      using Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  refine ⟨(n - 1).choose (k - 1), ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    (k * (c / g)) * g = c * k := by rw [mul_assoc, hc', mul_comm]
    _ = n * (n - 1).choose (k - 1) := hchoose.symm
    _ = (n / g * (n - 1).choose (k - 1)) * g := by rw [mul_right_comm, hn']

/-- A candidate divisor is in the reduced denominator precisely when all its
prime factors stay within the corresponding carry budgets. -/
private theorem denominator_dvd_iff {n k d : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hd : d ∣ n) :
    d ∣ n / Nat.gcd n (n.choose k) ↔
      ∀ q ∈ d.primeFactors,
        carryWeight q n k ≤ (q - 1) * (n.factorization q - d.factorization q) := by
  let c := n.choose k
  let g := Nat.gcd n c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hgd : g ∣ n := Nat.gcd_dvd_left _ _
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  have hden : n / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hgd) hg).ne'
  have hfac (q : ℕ) (hq : q ∈ d.primeFactors) :
      d.factorization q ≤ (n / g).factorization q ↔
        carryWeight q n k ≤ (q - 1) * (n.factorization q - d.factorization q) := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hq0 := hprime.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hq)
    have hdle := (Nat.factorization_prime_le_iff_dvd hd0 hn.ne').mpr hd q hprime
    let : Fact q.Prime := ⟨hprime⟩
    have hw : carryWeight q n k = (q - 1) * c.factorization q := by
      rw [Nat.factorization_def _ hprime]
      exact (sub_one_mul_padicValNat_choose_eq_sub_sum_digits hk).symm
    change d.factorization q ≤ (n / g).factorization q ↔ _
    rw [Nat.factorization_div hgd, Nat.factorization_gcd hn.ne' (Nat.choose_ne_zero hk)]
    change d.factorization q ≤ n.factorization q - min (n.factorization q)
      (c.factorization q) ↔ _
    rw [hw]
    constructor
    · intro h
      exact Nat.mul_le_mul_left _ (by omega)
    · intro h
      have := Nat.le_of_mul_le_mul_left h (Nat.sub_pos_of_lt hprime.one_lt)
      omega
  rw [← Nat.factorization_prime_le_iff_dvd hd0 hden]
  constructor
  · intro h q hq
    exact (hfac q hq).mp (h q (Nat.prime_of_mem_primeFactors hq))
  · intro h q hq
    by_cases hmem : q ∈ d.primeFactors
    · exact (hfac q hmem).mpr (h q hmem)
    · have hnd : ¬ q ∣ d := fun hqd => hmem (Nat.mem_primeFactors.mpr ⟨hq, hqd, hd0⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]

private theorem exists_minimal_divisor {L D : ℕ} (hLD : L < D) :
    ∃ d, d ∣ D ∧ L < d ∧ ∀ q ∈ d.primeFactors, d / q ≤ L := by
  have hex : ∃ d, d ∣ D ∧ L < d := ⟨D, dvd_refl D, hLD⟩
  let d := Nat.find hex
  have hd : d ∣ D ∧ L < d := Nat.find_spec hex
  refine ⟨d, hd.1, hd.2, ?_⟩
  intro q hq
  by_contra! h
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hlt : d / q < d := Nat.div_lt_self (by omega) (Nat.prime_of_mem_primeFactors hq).one_lt
  have hdvd : d / q ∣ D := (Nat.div_dvd_of_dvd hqd).trans hd.1
  exact (not_lt_of_ge (Nat.find_min' hex ⟨hdvd, h⟩)) hlt

private theorem criterion_iff {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    n ∈ OMA.answer ↔ Erdos700.f n = n / Erdos700.P n := by
  let L := Erdos700.P n
  have hpos : 0 < n := by omega
  obtain ⟨hLp, hLd⟩ : L.Prime ∧ L ∣ n := largest_prime hn
  have hhalf : L ≤ n / 2 := by
    obtain ⟨m, hm⟩ := hLd
    have hm2 : 2 ≤ m := by
      by_contra! h
      interval_cases m
      · simp at hm
        omega
      · exact hnp (by simpa [hm] using hLp)
    have h := Nat.mul_le_mul_left L hm2
    rw [← hm, mul_comm L 2] at h
    omega
  have hwitness : Erdos700.f n ≤ n / L :=
    (Erdos700.f_le n L hLp.one_lt hhalf).trans (gcd_choose_prime hpos hLp hLd).le
  have hmin :
      Erdos700.f n = n / L ↔
        ∀ k, 1 < k → k ≤ n / 2 → n / L ≤ Nat.gcd n (n.choose k) := by
    constructor
    · intro h k hk hk'
      rw [← h]
      exact Erdos700.f_le n k hk hk'
    · intro h
      obtain ⟨k, hk, hk', heq⟩ := Nat.sInf_mem
        (s := Erdos700.fSet n) ⟨_, Erdos700.f_mem n L hLp.one_lt hhalf⟩
      exact le_antisymm hwitness (by rw [Erdos700.f_eq, heq]; exact h k hk hk')
  have hbound (k : ℕ) :
      n / L ≤ Nat.gcd n (n.choose k) ↔ n / Nat.gcd n (n.choose k) ≤ L := by
    rw [Nat.div_le_iff_le_mul_of_dvd hLp.ne_zero hLd,
      Nat.div_le_iff_le_mul_of_dvd (Nat.gcd_pos_of_pos_left _ hpos).ne'
        (Nat.gcd_dvd_left _ _), mul_comm]
  change (¬ n.Prime ∧ 1 < n ∧ _) ↔ Erdos700.f n = n / L
  simp only [hnp, not_false_eq_true, hn, true_and]
  rw [hmin]
  constructor
  · intro h k hk hk'
    apply (hbound k).mpr
    by_contra! hlarge
    obtain ⟨d, hd, hLd', hminimal⟩ := exists_minimal_divisor hlarge
    have hdn : d ∣ n := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    obtain ⟨t, ht⟩ := hd.trans (denominator_dvd_index hpos (by omega : 0 < k))
    have hdpos : 0 < d := by omega
    have htpos : 0 < t := by
      by_contra! hzero
      simp [show t = 0 by omega] at ht
      omega
    have htt : t ≤ n / (2 * d) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hdpos)).mpr
      calc
        t * (2 * d) = 2 * k := by rw [ht]; ring
        _ ≤ n := by omega
    obtain ⟨q, hq, hcarry⟩ := h d (Nat.mem_divisors.mpr ⟨hdn, hpos.ne'⟩) hLd'
      hminimal t (Finset.mem_Icc.mpr ⟨htpos, htt⟩)
    rw [← ht] at hcarry
    exact (not_lt_of_ge ((denominator_dvd_iff hpos (by omega) hdn).mp hd q hq)) hcarry
  · intro h d hd hLd' _ t ht
    change L < d at hLd'
    have hdn := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := by omega
    have hdt : d * t ≤ n / 2 := by
      have h := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hdpos)).mp (Finset.mem_Icc.mp ht).2
      rw [show t * (2 * d) = 2 * (d * t) by ring] at h
      omega
    have hk : 1 < d * t := by
      have hle := Nat.mul_le_mul_left d (Finset.mem_Icc.mp ht).1
      rw [mul_one] at hle
      have := hLp.one_lt
      omega
    have hupper := (hbound (d * t)).mp (h (d * t) hk hdt)
    have hnot : ¬ d ∣ n / Nat.gcd n (n.choose (d * t)) := by
      intro hh
      have hden : 0 < n / Nat.gcd n (n.choose (d * t)) :=
        Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left _ hpos)
      exact (not_le_of_gt hLd') ((Nat.le_of_dvd hden hh).trans hupper)
    have hfail := mt (denominator_dvd_iff hpos (by omega) hdn).mpr hnot
    push Not at hfail
    exact hfail

end OMA.E700Criterion

theorem OMA.solution : Erdos700.erdos_700.parts.i.answer = OMA.answer →
    type_of% @Erdos700.erdos_700.parts.i := by
  intro h
  rw [h]
  ext n
  by_cases hnp : n.Prime
  · simp [OMA.answer, hnp]
  by_cases hn : 1 < n
  · simpa only [Set.mem_ofPred_eq, hnp, not_false_eq_true, hn, true_and] using
      (OMA.E700Criterion.criterion_iff hn hnp).symm
  · simp [OMA.answer, hn]
