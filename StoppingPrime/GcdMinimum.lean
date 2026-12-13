module

public import StoppingPrime.MainTheorem

@[expose] public section
open Finset Filter
open scoped Topology

namespace AsalSecim.Gn

/-- Exchange lemma for products. -/
theorem prod_exchange (T U : Finset ℕ) (w : ℕ → ℕ) (hw : ∀ x ∈ U, 1 ≤ w x)
    (hcard : T.card ≤ U.card)
    (hord : ∀ x ∈ T \ U, ∀ y ∈ U \ T, w x ≤ w y) :
    ∏ x ∈ T, w x ≤ ∏ x ∈ U, w x := by
  have hT : ∏ x ∈ T, w x = (∏ x ∈ T \ U, w x) * ∏ x ∈ T ∩ U, w x := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter T U), Finset.sdiff_union_inter]
  have hU : ∏ x ∈ U, w x = (∏ x ∈ U \ T, w x) * ∏ x ∈ T ∩ U, w x := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter U T), Finset.sdiff_union_inter]
  rw [hT, hU]
  apply Nat.mul_le_mul_right
  have hc : (T \ U).card ≤ (U \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T U
    have h2 := Finset.card_sdiff_add_card_inter U T
    rw [Finset.inter_comm] at h2
    omega
  by_cases hne : (U \ T).Nonempty
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (U \ T) w hne
    calc ∏ x ∈ T \ U, w x ≤ (w m) ^ (T \ U).card :=
          Finset.prod_le_pow_card _ _ _ (fun x hx => hord x hx m hm)
      _ ≤ (w m) ^ (U \ T).card := Nat.pow_le_pow_right (hw m (Finset.mem_sdiff.mp hm).1) hc
      _ ≤ ∏ x ∈ U \ T, w x := Finset.pow_card_le_prod _ _ _ (fun x hx => hmin x hx)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hc
    have : T \ U = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
    rw [this, hne]

/-- Factorization of a product of prime powers. -/
theorem fac_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ f p).factorization q = if q ∈ s then f q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hs p hp).ne_zero)]
  rw [Finset.sum_apply']
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with hq
  · rw [Finset.sum_eq_single q]
    · simp [(hs q hq).factorization]
    · intro p hp hpq
      simp [(hs p hp).factorization, hpq]
    · intro h; exact absurd hq h
  · apply Finset.sum_eq_zero
    intro p hp
    have : p ≠ q := fun h => hq (h ▸ hp)
    simp [(hs p hp).factorization, this]



def genA (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n+1)).filter Nat.Prime,
    p ^ (if exponent n p % 2 = 0 then 0 else if p ∈ S then 1 else exponent n p)

theorem prefixA_eq (n b : ℕ) : prefixA n b = genA n ((candidates n).filter (· ≤ b)) := by
  unfold prefixA genA
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  congr 1
  by_cases he : exponent n p % 2 = 0
  · simp [he]
  · simp only [he, ite_false]
    by_cases hb : p ≤ b
    · by_cases h3 : 3 ≤ exponent n p
      · have : p ∈ (candidates n).filter (· ≤ b) := by
          simp only [candidates, Finset.mem_filter]; exact ⟨⟨hp'.1, hp'.2, by omega, h3⟩, hb⟩
        simp [hb, this]
      · have h1 : exponent n p = 1 := by omega
        have : p ∉ (candidates n).filter (· ≤ b) := by
          simp only [candidates, Finset.mem_filter]; intro h; omega
        simp [hb, this, h1]
    · have : p ∉ (candidates n).filter (· ≤ b) := by
        simp only [Finset.mem_filter]; intro h; exact hb h.2
      simp [hb, this]

theorem genA_mul (n : ℕ) (S : Finset ℕ) (hS : S ⊆ candidates n) :
    genA n S * ∏ q ∈ S, q ^ (exponent n q - 1) = genA n ∅ := by
  have hsub : S ⊆ (Finset.range (n+1)).filter Nat.Prime := by
    intro q hq
    have := Finset.mem_filter.mp (hS hq)
    exact Finset.mem_filter.mpr ⟨this.1, this.2.1⟩
  have hrw : ∏ q ∈ S, q ^ (exponent n q - 1) =
      ∏ p ∈ (Finset.range (n+1)).filter Nat.Prime, p ^ (if p ∈ S then exponent n p - 1 else 0) := by
    rw [← Finset.prod_subset hsub]
    · apply Finset.prod_congr rfl
      intro q hq; simp [hq]
    · intro x _ hx; simp [hx]
  rw [hrw]; unfold genA; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add]; congr 1
  by_cases hpS : p ∈ S
  · have hc := Finset.mem_filter.mp (hS hpS)
    have h1 := hc.2.2.1
    have h3 := hc.2.2.2
    have h2 : ¬ exponent n p % 2 = 0 := by omega
    simp only [h2, hpS, ite_true, ite_false, Finset.notMem_empty]; omega
  · simp [hpS]

theorem genA_pos (n : ℕ) (S : Finset ℕ) : 0 < genA n S := by
  unfold genA
  exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)

theorem genA_dvd {n a v : ℕ} (h : feasible n a v) :
    genA n ((candidates n).filter (fun q => q ∣ Nat.gcd a v)) ∣ a := by
  obtain ⟨ha, hv, heq, _⟩ := h
  rw [← Nat.factorization_le_iff_dvd (genA_pos n _).ne' ha.ne']
  intro q
  unfold genA
  rw [fac_prod _ (fun p hp => (Finset.mem_filter.mp hp).2)]
  by_cases hq : q ∈ (Finset.range (n+1)).filter Nat.Prime
  · have hqp := (Finset.mem_filter.mp hq).2
    have hfac : a.factorization q + 2 * v.factorization q = exponent n q := by
      unfold exponent
      rw [← heq, Nat.factorization_mul ha.ne' (pow_ne_zero 2 hv.ne'), Nat.factorization_pow]
      simp
    simp only [hq, ite_true]
    by_cases he : exponent n q % 2 = 0
    · simp [he]
    · simp only [he, ite_false]
      by_cases hqS : q ∈ (candidates n).filter (fun q => q ∣ Nat.gcd a v)
      · simp only [hqS, ite_true]
        have hdvd : q ∣ a := dvd_trans (Finset.mem_filter.mp hqS).2 (Nat.gcd_dvd_left a v)
        exact (hqp.dvd_iff_one_le_factorization ha.ne').mp hdvd
      · simp only [hqS, ite_false]
        by_cases hv0 : v.factorization q = 0
        · omega
        · exfalso
          have hqv : q ∣ v := (hqp.dvd_iff_one_le_factorization hv.ne').mpr (by omega)
          have hqa : q ∣ a := (hqp.dvd_iff_one_le_factorization ha.ne').mpr (by omega)
          apply hqS
          simp only [candidates, Finset.mem_filter]
          exact ⟨⟨(Finset.mem_filter.mp hq).1, hqp, by omega, by omega⟩, Nat.dvd_gcd hqa hqv⟩
  · simp [hq]

theorem prodS_le {n a v : ℕ} (h : feasible n a v) :
    ∏ q ∈ (candidates n).filter (fun q => q ∣ Nat.gcd a v), q ≤ Nat.gcd a v := by
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h.1)
  apply Finset.prod_primes_dvd
  · intro q hq; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1.prime
  · intro q hq; exact (Finset.mem_filter.mp hq).2


theorem stop_spec {n p : ℕ} (h : stop n = some p) :
    (prefixA n p)^3 ≤ n.factorial ∧ ∀ b, b < p → ¬ (prefixA n b)^3 ≤ n.factorial := by
  change (List.range (n+1)).find? _ = some p at h
  rw [List.find?_range_eq_some] at h
  refine ⟨by simpa using h.1, fun b hb => ?_⟩
  have := h.2.2 b hb
  simpa using this

/-- The ordering hypothesis on reductions. -/
def Ordered (n p : ℕ) : Prop :=
  ∀ c ∈ candidates n, c ≤ p → ∀ q ∈ candidates n, c < q →
    q ^ (exponent n q - 1) ≤ c ^ (exponent n c - 1)

theorem min_of_order {n p : ℕ} (hstop : stop n = some p) (hord : Ordered n p)
    {a v : ℕ} (h : feasible n a v) : prefixG n p ≤ Nat.gcd a v := by
  by_contra hlt
  push Not at hlt
  set S := (candidates n).filter (fun q => q ∣ Nat.gcd a v) with hS
  have hSsub : S ⊆ candidates n := Finset.filter_subset _ _
  set C' := (candidates n).filter (· ≤ p) with hC'
  set C := (candidates n).filter (· ≤ p - 1) with hC
  have hprodS : ∏ q ∈ S, q < ∏ q ∈ C', q := lt_of_le_of_lt (prodS_le h) hlt
  have hcard : S.card < C'.card := by
    by_contra hge
    push Not at hge
    have := prod_exchange C' S (fun x => x)
      (fun x hx => (Finset.mem_filter.mp (hSsub hx)).2.1.one_le) hge
      (fun x hx y hy => by
        have hx1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        have hy1 := Finset.mem_sdiff.mp hy
        have : ¬ y ≤ p := fun hyp => hy1.2 (Finset.mem_filter.mpr ⟨hSsub hy1.1, hyp⟩)
        show x ≤ y
        omega)
    exact absurd hprodS (not_lt.mpr this)
  have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c0, hc0⟩ := hC'ne
  have hc0' := Finset.mem_filter.mp hc0
  have hp0 : 0 < p := lt_of_lt_of_le (Finset.mem_filter.mp hc0'.1).2.1.pos hc0'.2
  have hpc : p ∈ candidates n := positive_stop_is_candidate hp0 hstop
  have hCC' : C' = insert p C := by
    ext x
    simp only [hC', hC, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxp⟩
      by_cases hxe : x = p
      · exact Or.inl hxe
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (hx | ⟨hx, hxp⟩)
      · exact ⟨hx ▸ hpc, by omega⟩
      · exact ⟨hx, by omega⟩
  have hpC : p ∉ C := by
    simp only [hC, Finset.mem_filter]; intro hh; omega
  have hcardC : S.card ≤ C.card := by
    rw [hCC', Finset.card_insert_of_notMem hpC] at hcard; omega
  have hR := prod_exchange S C (fun q => q ^ (exponent n q - 1))
    (fun x hx => Nat.one_le_pow _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1.pos) hcardC
    (fun x hx y hy => by
      have hx1 := Finset.mem_sdiff.mp hx
      have hy1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
      have hxnot : ¬ x ≤ p - 1 := fun hxp => hx1.2 (Finset.mem_filter.mpr ⟨hSsub hx1.1, hxp⟩)
      exact hord y hy1.1 (by omega) x (hSsub hx1.1) (by omega))
  have hCsub : C ⊆ candidates n := Finset.filter_subset _ _
  have e1 := genA_mul n S hSsub
  have e2 := genA_mul n C hCsub
  have hRpos : 0 < ∏ q ∈ C, q ^ (exponent n q - 1) :=
    Finset.prod_pos (fun q hq => pow_pos (Finset.mem_filter.mp (hCsub hq)).2.1.pos _)
  have hAle : genA n C ≤ genA n S := by
    have : genA n C * ∏ q ∈ C, q ^ (exponent n q - 1) ≤ genA n S * ∏ q ∈ C, q ^ (exponent n q - 1) := by
      rw [e2, ← e1]; exact Nat.mul_le_mul_left _ hR
    exact Nat.le_of_mul_le_mul_right this hRpos
  have hfail := (stop_spec hstop).2 (p-1) (by omega)
  rw [prefixA_eq] at hfail
  apply hfail
  have hSa : genA n S ≤ a := Nat.le_of_dvd h.1 (genA_dvd h)
  calc (genA n C)^3 ≤ (genA n S)^3 := Nat.pow_le_pow_left hAle 3
    _ ≤ a^3 := Nat.pow_le_pow_left hSa 3
    _ ≤ n.factorial := h.2.2.2


def uOf (n b : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (n+1)).filter Nat.Prime,
    q ^ (if exponent n q % 2 = 0 then exponent n q / 2
         else if q ≤ b then (exponent n q - 1)/2 else 0)

theorem exponent_zero_of_not_mem {n q : ℕ} (h : q ∉ (Finset.range (n+1)).filter Nat.Prime) :
    exponent n q = 0 := by
  unfold exponent
  by_cases hq : q.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [hq.dvd_factorial]
    intro hle
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)
  · exact Nat.factorization_eq_zero_of_not_prime _ hq

theorem prefixA_pos (n b : ℕ) : 0 < prefixA n b := by
  rw [prefixA_eq]; exact genA_pos _ _

theorem uOf_pos (n b : ℕ) : 0 < uOf n b := by
  unfold uOf
  exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)

theorem prefixA_mul_u (n b : ℕ) : prefixA n b * (uOf n b)^2 = n.factorial := by
  apply Nat.eq_of_factorization_eq
    (Nat.mul_ne_zero (prefixA_pos n b).ne' (pow_ne_zero 2 (uOf_pos n b).ne'))
    (Nat.factorial_ne_zero n)
  intro q
  rw [Nat.factorization_mul (prefixA_pos n b).ne' (pow_ne_zero 2 (uOf_pos n b).ne'),
    Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = exponent n q
  unfold prefixA uOf
  rw [fac_prod _ (fun p hp => (Finset.mem_filter.mp hp).2),
    fac_prod _ (fun p hp => (Finset.mem_filter.mp hp).2)]
  by_cases hq : q ∈ (Finset.range (n+1)).filter Nat.Prime
  · simp only [hq, ite_true]
    by_cases he : exponent n q % 2 = 0
    · simp only [he, ite_true]; omega
    · simp only [he, ite_false]
      by_cases hb : q ≤ b
      · simp only [hb, ite_true]; omega
      · simp only [hb, ite_false]; omega
  · simp only [hq, ite_false]
    rw [exponent_zero_of_not_mem hq]

theorem gcd_prefix (n b : ℕ) : Nat.gcd (prefixA n b) (uOf n b) = prefixG n b := by
  have hG : prefixG n b = ∏ p ∈ (candidates n).filter (· ≤ b), p ^ (fun _ : ℕ => 1) p := by
    unfold prefixG; simp
  have hGpos : prefixG n b ≠ 0 := by
    unfold prefixG
    exact (Finset.prod_pos (fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1.pos)).ne'
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (prefixA_pos n b)).ne' hGpos
  intro q
  rw [Nat.factorization_gcd (prefixA_pos n b).ne' (uOf_pos n b).ne', hG,
    fac_prod _ (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1)]
  simp only [Finsupp.inf_apply]
  unfold prefixA uOf
  rw [fac_prod _ (fun p hp => (Finset.mem_filter.mp hp).2),
    fac_prod _ (fun p hp => (Finset.mem_filter.mp hp).2)]
  by_cases hq : q ∈ (Finset.range (n+1)).filter Nat.Prime
  · have hq' := Finset.mem_filter.mp hq
    simp only [hq, ite_true]
    by_cases he : exponent n q % 2 = 0
    · have : q ∉ (candidates n).filter (· ≤ b) := by
        simp only [candidates, Finset.mem_filter]; intro hh; omega
      simp [he, this]
    · simp only [he, ite_false]
      by_cases hb : q ≤ b
      · simp only [hb, ite_true]
        by_cases h3 : 3 ≤ exponent n q
        · have : q ∈ (candidates n).filter (· ≤ b) := by
            simp only [candidates, Finset.mem_filter]
            exact ⟨⟨hq'.1, hq'.2, by omega, h3⟩, hb⟩
          simp only [this, ite_true]
          apply le_antisymm
          · exact inf_le_left
          · exact le_inf le_rfl (by omega)
        · have : q ∉ (candidates n).filter (· ≤ b) := by
            simp only [candidates, Finset.mem_filter]; intro hh; omega
          have h1 : exponent n q = 1 := by omega
          simp [this, h1]
      · have : q ∉ (candidates n).filter (· ≤ b) := by
          simp only [Finset.mem_filter]; intro hh; exact hb hh.2
        simp [hb, this]
  · have : q ∉ (candidates n).filter (· ≤ b) := by
      simp only [candidates, Finset.mem_filter]
      intro hh; exact hq (Finset.mem_filter.mpr ⟨hh.1.1, hh.1.2.1⟩)
    simp [hq, this]

/-- Theorem 2, combinatorial form: under the ordering hypothesis the stopping pair
realises the minimum gcd. -/
theorem minimum_of_order {n p : ℕ} (hstop : stop n = some p) (hord : Ordered n p) :
    ∃ u, feasible n (prefixA n p) u ∧ Nat.gcd (prefixA n p) u = prefixG n p ∧
      ∀ a v, feasible n a v → prefixG n p ≤ Nat.gcd a v :=
  ⟨uOf n p, ⟨prefixA_pos n p, uOf_pos n p, prefixA_mul_u n p, (stop_spec hstop).1⟩,
    gcd_prefix n p, fun _ _ h => min_of_order hstop hord h⟩



noncomputable def gg (m : ℕ) : ℝ := Real.log m / ((m:ℝ) - 1)
noncomputable def dl : ℝ := Real.log 3 - 1

theorem dl_pos : 0 < dl := by
  unfold dl
  have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).mpr this
  linarith

theorem gg_step (m : ℕ) (hm : 2 ≤ m) : gg (m+1) ≤ gg m - dl / (m:ℝ)^2 := by
  have hx : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : (0:ℝ) < m := by linarith
  have hx1 : (0:ℝ) < (m:ℝ) - 1 := by linarith
  have hlog : Real.log ((m:ℝ)+1) - Real.log m ≤ 1/(m:ℝ) := by
    rw [← Real.log_div (by linarith) hx0.ne']
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((m:ℝ)+1)/m by positivity)
    have : ((m:ℝ)+1)/m - 1 = 1/(m:ℝ) := by field_simp; ring
    linarith
  have h3 : Real.log 3 ≤ Real.log ((m:ℝ)+1) := Real.log_le_log (by norm_num) (by linarith)
  have key : dl ≤ (m:ℝ) * Real.log m - ((m:ℝ)-1) * Real.log ((m:ℝ)+1) := by
    have hmul : (m:ℝ) * (Real.log ((m:ℝ)+1) - Real.log m) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog hx0.le
      rwa [mul_one_div_cancel hx0.ne'] at this
    unfold dl; nlinarith
  have heq : gg m - gg (m+1) =
      ((m:ℝ) * Real.log m - ((m:ℝ)-1) * Real.log ((m:ℝ)+1)) / ((m:ℝ) * ((m:ℝ)-1)) := by
    have hne0 : (m:ℝ) ≠ 0 := hx0.ne'
    have hne1 : (m:ℝ) - 1 ≠ 0 := hx1.ne'
    unfold gg
    rw [Nat.cast_succ, add_sub_cancel_right]
    field_simp
  have h1 : dl / (m:ℝ)^2 ≤ dl / ((m:ℝ) * ((m:ℝ)-1)) :=
    div_le_div_of_nonneg_left dl_pos.le (by positivity) (by nlinarith)
  have h2 : dl / ((m:ℝ) * ((m:ℝ)-1)) ≤ gg m - gg (m+1) := by
    rw [heq]; exact div_le_div_of_nonneg_right key (by positivity)
  linarith

theorem gg_anti (c q : ℕ) (hc : 2 ≤ c) (hq : c ≤ q) : gg q ≤ gg c := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have := gg_step k (by omega)
    have hd : 0 ≤ dl / (k:ℝ)^2 := div_nonneg dl_pos.le (by positivity)
    linarith


theorem exp_upper {n q : ℕ} (hq : q.Prime) : (q - 1) * exponent n q ≤ n := by
  unfold exponent
  rw [Nat.factorization_def _ hq, hq.sub_one_mul_multiplicity_factorial]
  exact Nat.sub_le _ _

theorem exp_lower {n c : ℕ} (hc : c.Prime) (hn : n ≠ 0) :
    n ≤ (c - 1) * (exponent n c + Nat.log c n + 1) := by
  have h := hc.sub_one_mul_multiplicity_factorial (n := n)
  have hsum : (c.digits n).sum ≤ (c.digits n).length * (c - 1) := by
    have := List.sum_le_length_nsmul (c.digits n) (c-1) (fun d hd => by
      have := Nat.digits_lt_base hc.one_lt hd; omega)
    simpa using this
  rw [Nat.length_digits c n hc.one_lt hn] at hsum
  have hle : (c.digits n).sum ≤ n := Nat.digit_sum_le c n
  unfold exponent; rw [Nat.factorization_def _ hc]
  rw [show (c-1) * (multiplicity c n.factorial + Nat.log c n + 1)
      = (c-1) * multiplicity c n.factorial + (Nat.log c n + 1) * (c-1) by ring]
  omega

theorem order_real {n c q : ℕ} (hc : c.Prime) (hq : q.Prime) (hcq : c < q) (hqn : q ≤ n)
    (hbig : 3 * Real.log n ≤ n * (dl / (c:ℝ)^2)) :
    q ^ exponent n q ≤ c ^ (exponent n c - 1) := by
  have hc2 : 2 ≤ c := hc.two_le
  have hn0 : n ≠ 0 := by omega
  have hcR : (2:ℝ) ≤ c := by exact_mod_cast hc2
  have hqR : (2:ℝ) < q := by exact_mod_cast (by omega : 2 < q)
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlc : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  -- upper bound for q
  have hU : ((q:ℝ) - 1) * (exponent n q : ℝ) ≤ n := by
    have := exp_upper (n := n) hq
    have h' : ((q - 1 : ℕ) : ℝ) * (exponent n q : ℝ) ≤ n := by exact_mod_cast this
    rwa [Nat.cast_sub hq.one_le, Nat.cast_one] at h'
  have hUq : (exponent n q : ℝ) * Real.log q ≤ n * gg q := by
    have h1 : (exponent n q : ℝ) ≤ n / ((q:ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    unfold gg
    calc (exponent n q : ℝ) * Real.log q ≤ n / ((q:ℝ) - 1) * Real.log q :=
          mul_le_mul_of_nonneg_right h1 hlq
      _ = n * (Real.log q / ((q:ℝ) - 1)) := by ring
  have hg : gg q ≤ gg c - dl / (c:ℝ)^2 :=
    le_trans (gg_anti (c+1) q (by omega) (by omega)) (gg_step c hc2)
  -- lower bound for c
  have hL : (n:ℝ) ≤ ((c:ℝ) - 1) * ((exponent n c : ℝ) + (Nat.log c n : ℝ) + 1) := by
    have := exp_lower (n := n) hc hn0
    have h' : (n:ℝ) ≤ ((c - 1 : ℕ) : ℝ) * (((exponent n c + Nat.log c n + 1 : ℕ)) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_sub hc.one_le] at h'
    push_cast at h'
    exact h'
  have hLc : n * gg c ≤ ((exponent n c : ℝ) + (Nat.log c n : ℝ) + 1) * Real.log c := by
    have h1 : (n:ℝ) / ((c:ℝ) - 1) ≤ (exponent n c : ℝ) + (Nat.log c n : ℝ) + 1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    unfold gg
    calc (n:ℝ) * (Real.log c / ((c:ℝ) - 1)) = n / ((c:ℝ) - 1) * Real.log c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hlc
  have hlogpow : (Nat.log c n : ℝ) * Real.log c ≤ Real.log n := by
    have hpow : c ^ Nat.log c n ≤ n := Nat.pow_log_le_self c hn0
    have hpowR : ((c:ℝ)) ^ Nat.log c n ≤ n := by exact_mod_cast hpow
    have := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at this
  have hlcn : Real.log c ≤ Real.log n :=
    Real.log_le_log (by linarith) (by exact_mod_cast (by omega : c ≤ n))
  have hsub : (exponent n c : ℝ) - 1 ≤ ((exponent n c - 1 : ℕ) : ℝ) := by
    by_cases h0 : exponent n c = 0
    · simp [h0]
    · rw [Nat.cast_sub (by omega)]; simp
  have hmain : (exponent n q : ℝ) * Real.log q ≤ ((exponent n c - 1 : ℕ) : ℝ) * Real.log c := by
    have h1 : ((exponent n c : ℝ) - 1) * Real.log c ≤ ((exponent n c - 1 : ℕ) : ℝ) * Real.log c :=
      mul_le_mul_of_nonneg_right hsub hlc
    have h2 : (n:ℝ) * gg q ≤ n * (gg c - dl / (c:ℝ)^2) := mul_le_mul_of_nonneg_left hg hnR.le
    nlinarith
  have hfin : ((q:ℝ)) ^ exponent n q ≤ ((c:ℝ)) ^ (exponent n c - 1) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hmain
  exact_mod_cast hfin

theorem scale_cube {n : ℕ} : (scale n)^3 = n := by
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem big_eventually (B : ℝ) (hB : 0 < B) : ∀ᶠ n : ℕ in atTop,
    ∀ c : ℕ, 0 < c → (c:ℝ) ≤ B * scale n → 3 * Real.log n ≤ n * (dl / (c:ℝ)^2) := by
  have hε : 0 < dl / (3 * B^2) := div_pos dl_pos (by positivity)
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).bound hε
  have h' := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h
  filter_upwards [h', eventually_gt_atTop 0] with n hn hpos c hc hcB
  have hnR : (0:ℝ) < n := by exact_mod_cast hpos
  have hs : 0 < scale n := Real.rpow_pos_of_pos hnR _
  have hlog : Real.log n ≤ dl / (3 * B^2) * scale n := by
    have := le_trans (le_abs_self _) hn
    have hsn : ‖(n:ℝ) ^ (1/3 : ℝ)‖ = scale n := Real.norm_of_nonneg hs.le
    rwa [hsn] at this
  have hcR : (0:ℝ) < c := by exact_mod_cast hc
  have hsq : (c:ℝ)^2 ≤ (B * scale n)^2 := pow_le_pow_left₀ hcR.le hcB 2
  have h1 : dl / (B * scale n)^2 ≤ dl / (c:ℝ)^2 :=
    div_le_div_of_nonneg_left dl_pos.le (by positivity) hsq
  have h2 : (n:ℝ) * (dl / (B * scale n)^2) = 3 * (dl / (3 * B^2) * scale n) := by
    rw [← scale_cube (n := n)]; field_simp
  have h3 : (n:ℝ) * (dl / (B * scale n)^2) ≤ n * (dl / (c:ℝ)^2) :=
    mul_le_mul_of_nonneg_left h1 hnR.le
  linarith


theorem ordered_eventually (hl : StopLimit) :
    ∀ᶠ n : ℕ in atTop, ∀ p, stop n = some p → Ordered n p := by
  have hB : 0 < coefficient + 1 := by linarith [coefficient_gt_one]
  have hlt := (tendsto_order.mp hl).2 (coefficient + 1) (by linarith)
  filter_upwards [hlt, big_eventually (coefficient + 1) hB, eventually_gt_atTop 0]
    with n hn hbig hpos p hp c hc hcp q hq hcq
  have hs : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hlast : lastPrime n = p := by simp [lastPrime, hp]
  rw [hlast] at hn
  have hpB : (p:ℝ) ≤ (coefficient + 1) * scale n := ((div_lt_iff₀ hs).mp hn).le
  have hc' := Finset.mem_filter.mp hc
  have hq' := Finset.mem_filter.mp hq
  have hcB : (c:ℝ) ≤ (coefficient + 1) * scale n :=
    le_trans (by exact_mod_cast hcp) hpB
  have hqn : q ≤ n := by have := Finset.mem_range.mp hq'.1; omega
  calc q ^ (exponent n q - 1) ≤ q ^ exponent n q :=
        Nat.pow_le_pow_right hq'.2.1.pos (Nat.sub_le _ _)
    _ ≤ c ^ (exponent n c - 1) :=
        order_real hc'.2.1 hq'.2.1 hcq hqn (hbig c hc'.2.1.pos hcB)

/-- Theorem 2 of the written proof: eventually the stopping pair has the minimum gcd,
and that minimum is the product of the candidate primes up to the stopping prime. -/
theorem minimum_eventually : MinimumEventually := by
  have hstop := UpperPhase.stop_unconditional
  filter_upwards [ordered_eventually hstop.1, hstop.2] with n ho hex
  obtain ⟨p, hp, _⟩ := hex
  obtain ⟨u, h1, h2, h3⟩ := minimum_of_order hp (ho p hp)
  exact ⟨p, u, hp, h1, h2, h3⟩

#check @minimum_eventually
#print axioms minimum_eventually

end AsalSecim.Gn
