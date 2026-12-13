module

public import Mathlib

@[expose] public section

/- Analytic estimate: prime windows and harmonic main term. -/
namespace AsalSecim
open Filter
open scoped BigOperators Topology

def feasible (n a u : ℕ) : Prop :=
  0 < a ∧ 0 < u ∧ a * u^2 = n.factorial ∧ a^3 ≤ n.factorial

def exponent (n p : ℕ) : ℕ := n.factorial.factorization p

def candidates (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun p =>
    p.Prime ∧ exponent n p % 2 = 1 ∧ 3 ≤ exponent n p

-- Value after processing the candidate primes up to cutoff b.
def prefixA (n b : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n+1)).filter Nat.Prime,
    p ^ (if exponent n p % 2 = 0 then 0
         else if p ≤ b then 1 else exponent n p)

def prefixG (n b : ℕ) : ℕ := ∏ p ∈ (candidates n).filter (· ≤ b), p

-- Includes an initially feasible state at cutoff 0 and can return none.
def stop (n : ℕ) : Option ℕ :=
  (List.range (n+1)).find? fun b => decide ((prefixA n b)^3 ≤ n.factorial)

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ (1/3 : ℝ)
noncomputable def coefficient : ℝ := Real.exp (Real.eulerMascheroniConstant + 2/3) / 2

-- The value 0 when no stop exists is paired with a separate existence goal.
def lastPrime (n : ℕ) : ℕ := (stop n).getD 0

def ExistsEventually : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ p, stop n = some p ∧ p ∈ candidates n

def MinimumEventually : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ p u, stop n = some p ∧ feasible n (prefixA n p) u ∧
    Nat.gcd (prefixA n p) u = prefixG n p ∧
    ∀ a v, feasible n a v → prefixG n p ≤ Nat.gcd a v

def StopLimit : Prop :=
  Tendsto (fun n : ℕ => (lastPrime n : ℝ) / scale n) atTop (𝓝 coefficient)

def GcdLimit : Prop :=
  Tendsto (fun n : ℕ => Real.log (prefixG n (lastPrime n) : ℝ) / scale n)
    atTop (𝓝 (coefficient / 2))

-- Absolute o(n) remainder at each fixed t>1.
def AnalyticEstimate : Prop :=
  ∀ t : ℝ, 1 < t →
    Tendsto (fun n : ℕ =>
      (Real.log (prefixA n ⌊t * scale n⌋₊ : ℝ)
       - (n : ℝ)/2 * (Real.log ((n : ℝ)/(t * scale n))
          + Real.eulerMascheroniConstant - Real.log 2)) / (n : ℝ))
      atTop (𝓝 0)

-- An exhaustive search for feasible pairs may bound both natural coordinates.
theorem feasible_bounds {n a u : ℕ} (h : feasible n a u) :
    a ≤ n.factorial ∧ u ≤ n.factorial := by
  obtain ⟨ha, hu, heq, _⟩ := h
  rw [← heq]
  have ha' : 1 ≤ a := ha
  have hu' : 1 ≤ u := hu
  have hs : 1 ≤ u^2 := by simpa [pow_two] using Nat.mul_le_mul hu' hu'
  constructor
  · simpa using (Nat.mul_le_mul_left a hs)
  · calc
      u = 1 * (u * 1) := by simp
      _ ≤ a * (u * u) := Nat.mul_le_mul ha' (Nat.mul_le_mul_left u hu')
      _ = a * u^2 := by simp [pow_two]

-- The two-sided comparison sufficient for the last-prime limit.
theorem limit_from_brackets (r : ℕ → ℝ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, c-ε < r n ∧ r n < c+ε) :
    Tendsto r atTop (𝓝 c) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hl, hr⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

-- Finite arithmetic checks using the actual cutoff implementation.
example : stop 8 = none := by decide +kernel
example : stop 9 = some 2 := by decide +kernel
example : feasible 9 70 72 ∧ Nat.gcd 70 72 = 2 := by
  unfold feasible
  decide

noncomputable def gap (n : ℕ) (t : ℝ) : ℝ :=
  (Real.log (prefixA n ⌊t * scale n⌋₊ : ℝ) - Real.log (n.factorial : ℝ)/3) / (n : ℝ)

noncomputable def analyticR (n : ℕ) (t : ℝ) : ℝ :=
  (Real.log (prefixA n ⌊t * scale n⌋₊ : ℝ) -
    (n : ℝ)/2 * (Real.log ((n : ℝ)/(t*scale n)) +
    Real.eulerMascheroniConstant - Real.log 2)) / (n : ℝ)

noncomputable def stirR (n : ℕ) : ℝ :=
  (Real.log (n.factorial : ℝ) - (n : ℝ)*Real.log (n : ℝ) + (n : ℝ)) / (n : ℝ)

theorem coefficient_gt_one : 1 < coefficient := by
  unfold coefficient
  have he := Real.add_one_le_exp (Real.eulerMascheroniConstant + 2/3)
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem gap_identity {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    gap n t = analyticR n t - stirR n / 3 + Real.log (coefficient/t)/2 := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < scale n := Real.rpow_pos_of_pos h _
  have hc : 0 < coefficient := lt_trans zero_lt_one coefficient_gt_one
  have hlog : Real.log (scale n) = (1/3 : ℝ) * Real.log (n : ℝ) := by
    unfold scale
    rw [Real.log_rpow h]
  unfold gap analyticR stirR
  rw [Real.log_div h.ne' (mul_pos ht hs).ne', Real.log_mul ht.ne' hs.ne',
    hlog, Real.log_div hc.ne' ht.ne']
  unfold coefficient
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  field_simp [h.ne'] <;> ring

theorem gap_limit (ha : AnalyticEstimate)
    (hs : Tendsto stirR atTop (𝓝 0)) {t : ℝ} (ht : 1 < t) :
    Tendsto (fun n => gap n t) atTop (𝓝 (Real.log (coefficient/t)/2)) := by
  have hA : Tendsto (fun n => analyticR n t) atTop (𝓝 0) := ha t ht
  have hlim := ((hA.sub (hs.div_const 3)).add_const (Real.log (coefficient/t)/2))
  have hconv : Tendsto
      (fun n => analyticR n t - stirR n / 3 + Real.log (coefficient/t)/2)
      atTop (𝓝 (Real.log (coefficient/t)/2)) := by simpa using hlim
  apply hconv.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (gap_identity hn (lt_trans zero_lt_one ht)).symm

-- The cutoff transfer specifies eventual implications at each fixed real test
-- point. The finite-search proof for the actual cutoff appears below.
def CutoffTransfer : Prop :=
  ∀ t : ℝ, 1 < t → ∀ᶠ n : ℕ in atTop,
    (0 < gap n t → t ≤ (lastPrime n : ℝ)/scale n) ∧
    (gap n t < 0 → (lastPrime n : ℝ)/scale n ≤ t)

theorem stop_limit_of_inputs (ha : AnalyticEstimate)
    (hs : Tendsto stirR atTop (𝓝 0)) (hcut : CutoffTransfer) : StopLimit := by
  unfold StopLimit
  apply tendsto_order.mpr
  constructor
  · intro a haC
    obtain ⟨t, hlow, htC⟩ := exists_between (max_lt haC coefficient_gt_one)
    have ht : 1 < t := lt_of_le_of_lt (le_max_right a 1) hlow
    have hpos : 0 < Real.log (coefficient/t)/2 := by
      have h1 : 1 < coefficient/t := (one_lt_div (by linarith : 0 < t)).mpr htC
      exact div_pos (Real.log_pos h1) (by norm_num)
    filter_upwards [(tendsto_order.mp (gap_limit ha hs ht)).1 0 hpos, hcut t ht]
      with n hn hc
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left a 1) hlow) (hc.1 hn)
  · intro b hb
    obtain ⟨t, hCt, htb⟩ := exists_between hb
    have ht : 1 < t := lt_trans coefficient_gt_one hCt
    have hcpos : 0 < coefficient := lt_trans zero_lt_one coefficient_gt_one
    have hneg : Real.log (coefficient/t)/2 < 0 := by
      apply div_neg_of_neg_of_pos _ (by norm_num)
      apply Real.log_neg (div_pos hcpos (by linarith))
      exact (div_lt_one (by linarith : 0 < t)).mpr hCt
    filter_upwards [(tendsto_order.mp (gap_limit ha hs ht)).2 0 hneg, hcut t ht]
      with n hn hc
    exact lt_of_le_of_lt (hc.2 hn) htb

/- Unconditional specialization of Mathlib's Stirling theorem.
   R(n) = (log(stirlingSeq n) + (log 2 + log n)/2) / n, for positive n. -/
theorem factorial_error_zero : Tendsto stirR atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp hn
  have hS : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have h1 := hS.mul hi
  have h2 := (hi.const_mul (Real.log 2)).add hl
  have hlim : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)*(n:ℝ)⁻¹ +
      (Real.log 2*(n:ℝ)⁻¹ + Real.log (n:ℝ)/(n:ℝ))/2) atTop (𝓝 0) := by
    simpa using h1.add (h2.div_const 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hpos
  have hp : (0:ℝ) < n := by exact_mod_cast hpos
  unfold stirR
  rw [Stirling.log_stirlingSeq_formula n, Real.log_mul (by norm_num) hp.ne',
      Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hp.ne'] <;> ring

theorem prefix_pos (n b : ℕ) : 0 < prefixA n b := by
  unfold prefixA
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

theorem prefix_anti (n : ℕ) : Antitone (prefixA n) := by
  intro i j hij
  unfold prefixA
  apply Finset.prod_le_prod'
  intro p hp
  apply Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.pos
  split_ifs <;> omega

theorem prefix_cap (n b : ℕ) : prefixA n (min b n) = prefixA n b := by
  unfold prefixA
  apply Finset.prod_congr rfl
  intro p hp
  have hpn : p ≤ n := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    omega
  simp [le_min_iff, hpn]

theorem search_snoc (f : ℕ → Bool) (xs : List ℕ) (k : ℕ) :
    (xs ++ [k]).find? f =
      (match xs.find? f with
       | some p => some p
       | none => if f k then some k else none) := by
  induction xs with
  | nil => simp [List.find?]
  | cons a xs ih =>
    cases h : f a <;> simp [List.find?, h, ih]

-- The first true predicate in a finite range occurs at or before any witness.
theorem search_before (f : ℕ → Bool) (N k : ℕ) (hk : k < N) (hf : f k = true) :
    ∃ p ≤ k, (List.range N).find? f = some p := by
  induction N generalizing k with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, search_snoc]
    by_cases h : k < N
    · obtain ⟨p,hp,he⟩ := ih k h hf
      exact ⟨p,hp,by simp [he]⟩
    · have heq : k = N := by omega
      subst k
      cases he : (List.range N).find? f with
      | none => exact ⟨N,le_rfl,by simp [hf]⟩
      | some p =>
        have hmem := List.mem_of_find?_eq_some he
        exact ⟨p,(List.mem_range.mp hmem).le,by simp⟩

theorem stop_before {n b : ℕ} (h : (prefixA n b)^3 ≤ n.factorial) :
    ∃ p ≤ b, stop n = some p := by
  obtain ⟨p,hp,he⟩ := search_before
    (fun k => decide ((prefixA n k)^3 ≤ n.factorial)) (n+1) (min b n)
    (by omega) (by simpa [prefix_cap] using h)
  exact ⟨p,le_trans hp (min_le_left _ _),he⟩

-- Sander's first half-box can be encoded exactly with natural remainders:
-- {n/(2d)} >= 1/2 iff the exponent contribution floor(n/d) is odd.
theorem parity_box (n d : ℕ) (hd : 0 < d) :
    n / d % 2 = 1 ↔ d ≤ n % (2*d) := by
  let r := n % (2*d)
  let q := n / (2*d)
  have hr : r < 2*d := Nat.mod_lt _ (by omega)
  have hrepr : r + d*(2*q) = n := by
    dsimp [r,q]
    rw [show d*(2*(n/(2*d))) = 2*d*(n/(2*d)) by ring]
    exact Nat.mod_add_div _ _
  have hdiv : n/d = r/d + 2*q := by
    calc
      n/d = (r + (2*q)*d)/d := by rw [Nat.mul_comm (2*q) d, hrepr]
      _ = r/d + 2*q := Nat.add_mul_div_right _ _ hd
  have hrmod : n/d % 2 = r/d % 2 := by
    calc
      n/d % 2 = (r/d + 2*q) % 2 := congrArg (fun k : ℕ => k % 2) hdiv
      _ = r/d % 2 := Nat.add_mul_mod_self_left _ _ _
  change n/d % 2 = 1 ↔ d ≤ r
  rw [hrmod]
  by_cases lo : d ≤ r
  · have hone : r/d = 1 := Nat.div_eq_of_lt_le (by simpa using lo) (by simpa using hr)
    simp [hone, lo]
  · have hz := Nat.div_eq_of_lt (lt_of_not_ge lo : r < d)
    simp [hz, lo]

theorem gap_compare {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (0 < gap n t → n.factorial < (prefixA n ⌊t*scale n⌋₊)^3) ∧
    (gap n t < 0 → (prefixA n ⌊t*scale n⌋₊)^3 ≤ n.factorial) := by
  let a := prefixA n ⌊t*scale n⌋₊
  have hA : (0:ℝ) < a := by exact_mod_cast prefix_pos n ⌊t*scale n⌋₊
  have hF : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  change (0 < (Real.log (a:ℝ) - Real.log (n.factorial:ℝ)/3)/(n:ℝ) → _) ∧
    ((Real.log (a:ℝ) - Real.log (n.factorial:ℝ)/3)/(n:ℝ) < 0 → _)
  have hp : (0:ℝ) < (a:ℝ)^3 := pow_pos hA _
  constructor
  · intro h
    have hx := (lt_div_iff₀ hN).mp h
    simp only [zero_mul] at hx
    have hc : (n.factorial:ℝ) < (a:ℝ)^3 := (Real.log_lt_log_iff hF hp).mp (by
      rw [Real.log_pow]; push_cast; linarith)
    exact_mod_cast hc
  · intro h
    have hx := (div_lt_iff₀ hN).mp h
    simp only [zero_mul] at hx
    have hc : (a:ℝ)^3 < (n.factorial:ℝ) := (Real.log_lt_log_iff hp hF).mp (by
      rw [Real.log_pow]; push_cast; linarith)
    exact_mod_cast hc.le

theorem cutoff_from_estimate (ha : AnalyticEstimate) : CutoffTransfer := by
  let T := coefficient + 1
  have hT : 1 < T := by dsimp [T]; linarith [coefficient_gt_one]
  have hC : 0 < coefficient := lt_trans zero_lt_one coefficient_gt_one
  have hneg : Real.log (coefficient/T)/2 < 0 := by
    apply div_neg_of_neg_of_pos _ (by norm_num)
    apply Real.log_neg (div_pos hC (by linarith))
    exact (div_lt_one (by linarith : 0 < T)).mpr (by dsimp [T]; linarith)
  have hstop := (tendsto_order.mp (gap_limit ha factorial_error_zero hT)).2 0 hneg
  intro t ht
  filter_upwards [hstop, eventually_gt_atTop (0:ℕ)] with n hbig hn
  have hs : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have htn : 0 ≤ t * scale n := mul_nonneg (by linarith) hs.le
  let b := ⌊t * scale n⌋₊
  obtain ⟨p,_,hfound⟩ := stop_before ((gap_compare hn T).2 hbig)
  have hpass : (prefixA n p)^3 ≤ n.factorial := by
    change (List.range (n+1)).find? _ = some p at hfound
    simpa using List.find?_some hfound
  have heq : lastPrime n = p := by simp [lastPrime, hfound]
  rw [heq]
  constructor
  · intro hg
    have hfail := (gap_compare hn t).1 hg
    have hbp : b < p := by
      by_contra! hh
      have hle := prefix_anti n hh
      have hpow : (prefixA n b)^3 ≤ (prefixA n p)^3 := Nat.pow_le_pow_left hle 3
      exact (not_lt_of_ge (le_trans hpow hpass)) hfail
    exact (le_div_iff₀ hs).mpr (Nat.lt_of_floor_lt hbp).le
  · intro hg
    obtain ⟨q,hq,hqfound⟩ := stop_before ((gap_compare hn t).2 hg)
    have he : q = p := Option.some.inj (hqfound.symm.trans hfound)
    subst q
    apply (div_le_iff₀ hs).mpr
    exact le_trans (by exact_mod_cast hq : (p:ℝ) ≤ (⌊t * scale n⌋₊:ℝ)) (Nat.floor_le htn)

theorem stop_limit_from_analytic_estimate (ha : AnalyticEstimate) : StopLimit :=
  stop_limit_of_inputs ha factorial_error_zero (cutoff_from_estimate ha)

-- An integer cutoff can change prefixA only at a candidate prime.
theorem unchanged_before {n p : ℕ} (hp : 0 < p) (h : p ∉ candidates n) :
    prefixA n (p-1) = prefixA n p := by
  unfold prefixA
  apply Finset.prod_congr rfl
  intro q hq
  by_cases he : exponent n q % 2 = 0
  · simp [he]
  by_cases hqp : q = p
  · subst q
    have he1 : exponent n p = 1 := by
      by_contra hn
      apply h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
        (Finset.mem_filter.mp hq).2, by omega, by omega⟩
    simp [he1]
  · have hiff : q ≤ p-1 ↔ q ≤ p := by omega
    simp [he,hiff]

theorem exists_from_stop_limit (hl : StopLimit) : ExistsEventually := by
  have hc : 0 < coefficient := lt_trans zero_lt_one coefficient_gt_one
  have hlast := (tendsto_order.mp hl).1 0 hc
  filter_upwards [hlast] with n hn
  change 0 < (lastPrime n : ℝ)/scale n at hn
  cases he : stop n with
  | none => simp [lastPrime, he] at hn
  | some p =>
    refine ⟨p,by first | rfl | exact he,?_⟩
    have hp : 0 < p := by
      by_contra! h
      have hz : p = 0 := by omega
      simp [lastPrime, he, hz] at hn
    by_contra h
    have hpass : (prefixA n p)^3 ≤ n.factorial := by
      change (List.range (n+1)).find? _ = some p at he
      simpa using List.find?_some he
    have hprev : (prefixA n (p-1))^3 ≤ n.factorial := by
      rw [unchanged_before hp h]; exact hpass
    obtain ⟨q,hq,hfound⟩ := stop_before hprev
    have heq : q = p := Option.some.inj (hfound.symm.trans he)
    omega

-- Local candidate density and discrete minimization are separately visible.
def DensityAtCubeScale : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ =>
    Real.log (prefixG n ⌊t*scale n⌋₊ : ℝ)/scale n) atTop (𝓝 (t/2))

theorem prefixG_mono (n : ℕ) : Monotone (prefixG n) := by
  intro i j hij
  unfold prefixG
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      le_trans (Finset.mem_filter.mp hp).2 hij⟩
  · intro p hp _
    exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1).one_lt.le

theorem prefixG_pos (n b : ℕ) : 0 < prefixG n b := by
  unfold prefixG
  apply Finset.prod_pos
  intro p hp
  exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1).pos

theorem gcd_limit_from_density (hl : StopLimit) (hd : DensityAtCubeScale) : GcdLimit := by
  have hc : 0 < coefficient := lt_trans zero_lt_one coefficient_gt_one
  unfold GcdLimit
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hmax : max 0 (2*a) < coefficient := max_lt hc (by linarith)
    obtain ⟨t,ht,htC⟩ := exists_between hmax
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hat : a < t/2 := by linarith [lt_of_le_of_lt (le_max_right 0 (2*a)) ht]
    filter_upwards [(tendsto_order.mp hl).1 t htC,
      (tendsto_order.mp (hd t ht0)).1 a hat, eventually_gt_atTop (0:ℕ)] with n hP hG hn
    have hs : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hreal := (lt_div_iff₀ hs).mp hP
    have hle : ⌊t*scale n⌋₊ ≤ lastPrime n := by
      have hh := le_trans (Nat.floor_le (mul_nonneg ht0.le hs.le)) hreal.le
      exact_mod_cast hh
    apply lt_of_lt_of_le hG
    apply div_le_div_of_nonneg_right _ hs.le
    apply Real.log_le_log (by exact_mod_cast prefixG_pos n ⌊t*scale n⌋₊)
    exact_mod_cast prefixG_mono n hle
  · intro b hb
    obtain ⟨t,hCt,ht⟩ := exists_between (show coefficient < 2*b by linarith)
    have ht0 := lt_trans hc hCt
    filter_upwards [(tendsto_order.mp hl).2 t hCt,
      (tendsto_order.mp (hd t ht0)).2 b (by linarith), eventually_gt_atTop (0:ℕ)] with n hP hG hn
    have hs : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hreal := (div_lt_iff₀ hs).mp hP
    have hle : lastPrime n ≤ ⌊t*scale n⌋₊ := Nat.le_floor hreal.le
    apply lt_of_le_of_lt _ hG
    apply div_le_div_of_nonneg_right _ hs.le
    apply Real.log_le_log (by exact_mod_cast prefixG_pos n (lastPrime n))
    exact_mod_cast prefixG_mono n hle

def PublicationClaim : Prop :=
  AnalyticEstimate ∧ ExistsEventually ∧ StopLimit ∧ MinimumEventually ∧ GcdLimit

theorem reduction (a : AnalyticEstimate) (m : MinimumEventually) (d : DensityAtCubeScale) :
    PublicationClaim := by
  have h := stop_limit_from_analytic_estimate a
  exact ⟨a,exists_from_stop_limit h,h,m,gcd_limit_from_density h d⟩

#print axioms AsalSecim.factorial_error_zero
#print axioms AsalSecim.reduction

-- Legendre truncation at the square and cube transitions.
theorem exponent_above_sqrt {n p : ℕ} (hp : p.Prime) (h : n < p^2) :
    exponent n p = n / p := by
  unfold exponent
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : (2:ℕ) ≠ 0) h)]
  rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide +kernel]
  simp

theorem exponent_above_cuberoot {n p : ℕ} (hp : p.Prime) (h : n < p^3) :
    exponent n p = n / p + n / p^2 := by
  unfold exponent
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : (3:ℕ) ≠ 0) h)]
  rw [show Finset.Ico 1 3 = ({1,2} : Finset ℕ) by decide +kernel]
  simp

-- Work with the actual factors of prefixA, including the one retained copy.
def usedFactor (n b p : ℕ) : ℕ :=
  p ^ (if exponent n p % 2 = 0 then 0 else if p ≤ b then 1 else exponent n p)

def primeSet (n : ℕ) := (Finset.range (n+1)).filter Nat.Prime

noncomputable def weight (n b p : ℕ) : ℝ := Real.log (usedFactor n b p : ℝ)

noncomputable def low (n b : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ primeSet n, if (p:ℝ) ≤ y then weight n b p else 0

noncomputable def high (n b : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ primeSet n, if (p:ℝ) ≤ y then 0 else weight n b p

theorem split_exact (n b : ℕ) (y : ℝ) :
    low n b y + high n b y = Real.log (prefixA n b : ℝ) := by
  change _ = Real.log ((∏ p ∈ primeSet n, usedFactor n b p : ℕ) : ℝ)
  rw [Nat.cast_prod, Real.log_prod]
  · unfold low high
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : (p:ℝ) ≤ y <;> simp [h,weight]
  · intro p hp
    have h : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hu : 0 < usedFactor n b p := pow_pos h _
    exact_mod_cast hu.ne'

-- The odd block m=2j+1 has weight m * (1/m - 1/(m+1)).
noncomputable def unitWeight (j : ℕ) : ℝ := 1/(2*((j:ℝ)+1))

theorem odd_block_weight (j : ℕ) :
    (2*(j:ℝ)+1) * (1/(2*(j:ℝ)+1) - 1/(2*(j:ℝ)+2)) = unitWeight j := by
  unfold unitWeight
  have h : (0:ℝ) ≤ j := by positivity
  field_simp <;> first | ring | positivity

theorem sum_unitWeight (k : ℕ) :
    (∑ j ∈ Finset.range k, unitWeight j) = (harmonic k : ℝ)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ]
    push_cast
    unfold unitWeight
    have h : (0:ℝ) < (k:ℝ)+1 := by positivity
    field_simp <;> ring

-- A uniform relative short-interval error is amplified by precisely H_k/2.
theorem accumulated_block_error (k : ℕ) (u : ℕ → ℝ) (e : ℝ)
    (h : ∀ j ∈ Finset.range k, |u j - unitWeight j| ≤ e * unitWeight j) :
    |(∑ j ∈ Finset.range k, u j) - (harmonic k : ℝ)/2| ≤ e*((harmonic k : ℝ)/2) := by
  rw [← sum_unitWeight, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply abs_le.mpr
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun j hj => (abs_le.mp (h j hj)).1)
  · exact Finset.sum_le_sum (fun j hj => (abs_le.mp (h j hj)).2)

noncomputable def yCut (n k : ℕ) : ℝ := (n:ℝ)/(2*(k:ℝ))

-- k is general, so the analytic sources may select any suitable k(n).
-- Suggested specialization k(n) ~ n^(1/10).
def LowPrimeEstimate (k : ℕ → ℕ) : Prop :=
  ∀ t : ℝ, 1 < t → Tendsto (fun n : ℕ =>
    low n ⌊t*scale n⌋₊ (yCut n (k n))/(n:ℝ) -
    Real.log (yCut n (k n)/(t*scale n))/2) atTop (𝓝 0)

def HighPrimeEstimate (k : ℕ → ℕ) : Prop :=
  ∀ t : ℝ, 1 < t → Tendsto (fun n : ℕ =>
    high n ⌊t*scale n⌋₊ (yCut n (k n))/(n:ℝ) -
    (harmonic (k n) : ℝ)/2) atTop (𝓝 0)

-- The upper-prime input reduces further to a finite block identification and a
-- pointwise estimate for the log-weighted prime mass in each short interval.
theorem high_from_block_bounds (k : ℕ → ℕ) (u : ℕ → ℕ → ℝ) (err : ℕ → ℝ)
    (hid : ∀ t : ℝ, 1 < t → ∀ᶠ n : ℕ in atTop,
      high n ⌊t*scale n⌋₊ (yCut n (k n))/(n:ℝ) =
        ∑ j ∈ Finset.range (k n), u n j)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (k n),
      |u n j - unitWeight j| ≤ err n * unitWeight j)
    (he : Tendsto (fun n => err n*((harmonic (k n):ℝ)/2)) atTop (𝓝 0)) :
    HighPrimeEstimate k := by
  intro t ht
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hsmall := (tendsto_order.mp he).2 ε hε
  apply eventually_atTop.mp
  filter_upwards [hid t ht,hb,hsmall] with n hn hbound hεn
  rw [Real.dist_eq, sub_zero, hn]
  exact lt_of_le_of_lt (accumulated_block_error _ _ _ hbound) hεn

theorem analytic_from_windows (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hl : LowPrimeEstimate k) (hh : HighPrimeEstimate k) : AnalyticEstimate := by
  intro t ht
  have hH : Tendsto (fun n : ℕ => (harmonic (k n) : ℝ) - Real.log (k n : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp hk
  have hz := ((hl t ht).add (hh t ht)).add
    ((hH.sub_const Real.eulerMascheroniConstant).div_const 2)
  have he := hk.eventually (eventually_gt_atTop (0:ℕ))
  have hconv : Tendsto (fun n : ℕ =>
    (low n ⌊t*scale n⌋₊ (yCut n (k n))/(n:ℝ) -
      Real.log (yCut n (k n)/(t*scale n))/2) +
    (high n ⌊t*scale n⌋₊ (yCut n (k n))/(n:ℝ) - (harmonic (k n):ℝ)/2) +
    (((harmonic (k n):ℝ) - Real.log (k n:ℝ) - Real.eulerMascheroniConstant)/2))
    atTop (𝓝 0) := by simpa using hz
  apply hconv.congr'
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hkn hn
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hK : (0:ℝ) < k n := by exact_mod_cast hkn
  have hx : 0 < t*scale n := mul_pos (by linarith) (Real.rpow_pos_of_pos hN _)
  have hy : 0 < yCut n (k n) := div_pos hN (mul_pos (by norm_num) hK)
  rw [← split_exact n ⌊t*scale n⌋₊ (yCut n (k n))]
  rw [Real.log_div hy.ne' hx.ne', Real.log_div hN.ne' hx.ne']
  have hylog : Real.log (yCut n (k n)) =
      Real.log (n:ℝ) - (Real.log 2 + Real.log (k n:ℝ)) := by
    unfold yCut
    rw [Real.log_div hN.ne' (mul_pos (by norm_num) hK).ne',
        Real.log_mul (by norm_num) hK.ne']
  rw [hylog]
  field_simp [hN.ne'] <;> ring

#print axioms AsalSecim.accumulated_block_error
#print axioms AsalSecim.analytic_from_windows

-- This is the actual normalized prime sum on n/(m+1) < p <= n/m,
-- with m=2j+1. Each prime contributes m log p / n.
noncomputable def oddBlock (n j : ℕ) : ℝ :=
  (∑ p ∈ primeSet n, if n/p = 2*j+1 then (n/p : ℕ)*Real.log (p:ℝ) else 0)/(n:ℝ)

theorem select_odd (m k : ℕ) (z : ℝ) :
    (∑ j ∈ Finset.range k, if m = 2*j+1 then z else 0) =
      if m < 2*k ∧ m%2=1 then z else 0 := by
  by_cases h : m < 2*k ∧ m%2=1
  · have hm : m/2 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have he (j : ℕ) : m = 2*j+1 ↔ m/2=j := by omega
    simp [he,h,hm]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk := Finset.mem_range.mp hj
    rw [if_neg (by omega)]

-- A finite identity. The hypotheses only place the cutoff above the stopping
-- window and above the square root, before any prime distribution is used.
theorem exact_high_blocks {n k b : ℕ} (hk : 0<k)
    (hb : (b:ℝ) ≤ yCut n k) (hsq : (n:ℝ) ≤ (yCut n k)^2) :
    high n b (yCut n k)/(n:ℝ) = ∑ j ∈ Finset.range k, oddBlock n j := by
  unfold high oddBlock
  rw [← Finset.sum_div, Finset.sum_comm]
  apply congrArg (fun z : ℝ => z/(n:ℝ))
  apply Finset.sum_congr rfl
  intro p hp
  have hPrime : p.Prime := (Finset.mem_filter.mp hp).2
  have hd : (0:ℝ) < 2*(k:ℝ) := by positivity
  have hcut : yCut n k < (p:ℝ) ↔ n/p < 2*k := by
    unfold yCut
    rw [div_lt_iff₀ hd, Nat.div_lt_iff_lt_mul hPrime.pos]
    rw [mul_comm (p:ℝ)]
    norm_cast
  rw [select_odd]
  by_cases h : (p:ℝ) ≤ yCut n k
  · have hnq : ¬ n/p < 2*k := fun hc => (not_lt_of_ge h) (hcut.mpr hc)
    simp [h,hnq]
  · have hyp := lt_of_not_ge h
    have hbp : ¬p ≤ b := by
      intro hh
      have h' : (p:ℝ) ≤ b := by exact_mod_cast hh
      exact h (h'.trans hb)
    have hy0 : 0 ≤ yCut n k := div_nonneg (Nat.cast_nonneg _) hd.le
    have hs : n < p^2 := by
      have h' : (n:ℝ) < (p:ℝ)^2 := by
        nlinarith [mul_pos (sub_pos.mpr hyp) (show 0 < (p:ℝ) + yCut n k by linarith)]
      exact_mod_cast h'
    have hex := exponent_above_sqrt hPrime hs
    by_cases he : n/p%2=0
    · have he' : ¬n/p%2=1 := by omega
      simp [h,weight,usedFactor,hex,he,he']
    · have he' : n/p%2=1 := by omega
      simp [h,weight,usedFactor,hex,he,he',hbp,hcut.mp hyp,Real.log_pow]

#print axioms AsalSecim.exact_high_blocks

-- Fixed choice used in the written proof. The exponent is real.
noncomputable def paperK (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1/10 : ℝ)⌉₊

/- 01. Üst aralık.
Amaç: Büyük asalların gerçek katkısının n ile bölümü ile H_k/2 arasındaki
fark sıfıra gider. exact_high_blocks bu katkının hangi toplam olduğunu verir.
Aşağıdaki yardımcı ispat, gereken üç girdiyi ayrı ayrı gösterir:
kesim noktasının konumu, tek tek blokların hatası ve biriken hata.
Son hedefte bu girdilerin tamamı paperK için ispatlanmalıdır. -/
theorem high_step_for_paper
    (err : ℕ → ℝ)
    (geom : ∀ t : ℝ, 1 < t → ∀ᶠ n : ℕ in atTop,
      0 < paperK n ∧ (⌊t*scale n⌋₊ : ℝ) ≤ yCut n (paperK n) ∧
      (n : ℝ) ≤ (yCut n (paperK n))^2)
    (blocks : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (paperK n),
      |oddBlock n j - unitWeight j| ≤ err n * unitWeight j)
    (total : Tendsto (fun n => err n*((harmonic (paperK n):ℝ)/2)) atTop (𝓝 0)) :
    HighPrimeEstimate paperK := by
  refine high_from_block_bounds paperK oddBlock err ?_ blocks total
  intro t ht
  filter_upwards [geom t ht] with n hn
  exact exact_high_blocks hn.1 hn.2.1 hn.2.2

#print axioms AsalSecim.high_step_for_paper

/- Üst aralık için yazılı ispat (Montgomery–Vaughan, bölüm 28.5,
Teorem 28.5, (28.31) ve hemen ardından verilen θ biçimi).
https://personal.science.psu.edu/rcv4/Vol3/Vol3.pdf

K = ⌈n^(1/10)⌉, y = n/(2K). Sabit t > 1 için sonunda y hem
t n^(1/3)'ten hem √n'den büyüktür, çünkü y ~ n^(9/10)/2.
Böylece exact_high_blocks geçerlidir.
m = 2j+1, 0 ≤ j < K olsun. Bu blokta n/(m+1) < p ≤ n/m.
z = n/(m+1), h = z/m yazalım. Blok toplamı m(θ(z+h)-θ(z))/n'dir.
Burada θ(u) = ∑_{p ≤ u} log p, toplam asallar üzerindedir.
Büyük n için m+1 ≤ 2K ≤ 4n^(1/10), z ≥ n^(9/10)/4,
n^(4/5)/16 ≤ h ≤ z ≤ n. Dolayısıyla h, z^(7/12) ile çarpılan
her sabit log kuvvetini sonunda bütün bloklarda aşar.
Teoremde G(z) = (log z)^3 seçelim. Üstel hata da O(1/G(z))
ve log z, log n ile aynı mertebededir. Tüm j için tek bir sabitle
θ(z+h)-θ(z) = h(1 + O((log n)^(-3))).
mh/n = 1/(m+1) = 1/(2(j+1)). Bu ağırlıkların toplamı H_K/2.
H_K ≤ 1+log K olduğundan normalize üst toplam ile H_K/2
arasındaki mutlak fark O((log n)^(-2)) ve sıfıra gider.

Aşağıdaki Lean bildirimleri K'nin büyümesini, blok uçlarını ve
iki aralık tahmininden çıkan sonucu ifade eder. Yukarıdaki kısa
aralık teoreminin θ tahmini Lean'de hâlâ biçimselleştirilmelidir. -/

theorem paperK_tendsto : Tendsto paperK atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp hn)

theorem quotient_block_ends {n p m : ℕ} (hp : 0 < p) :
    n / p = m ↔ m * p ≤ n ∧ n < (m+1) * p := by
  have h₁ : m ≤ n / p ↔ m * p ≤ n := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp : m ≤ n / p ↔ _)
  have h₂ : n / p < m+1 ↔ n < (m+1) * p := by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp : n / p < m+1 ↔ _)
  rw [← h₁, ← h₂]
  omega

theorem stop_from_both_ranges (upper : HighPrimeEstimate paperK)
    (lower : LowPrimeEstimate paperK) : StopLimit :=
  stop_limit_from_analytic_estimate (analytic_from_windows paperK paperK_tendsto lower upper)

#print axioms paperK_tendsto
#print axioms quotient_block_ends
#print axioms stop_from_both_ranges

/- Üst aralık. (m+1)p > n ve mp ≤ n, θ farkındaki sol açık ve sağ
kapalı uçlardır. Toplam yalnızca p ≤ n asallarını içerir. -/
noncomputable def blockPrimeLog (n m : ℕ) : ℝ :=
  ∑ p ∈ primeSet n, if m*p ≤ n ∧ n < (m+1)*p then Real.log (p:ℝ) else 0

theorem oddBlock_prime_log (n j : ℕ) :
    oddBlock n j = ((2*j+1 : ℕ) : ℝ) * blockPrimeLog n (2*j+1) / n := by
  unfold oddBlock blockPrimeLog
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  have h := quotient_block_ends (n := n) (m := 2*j+1) hprime.pos
  by_cases he : n/p = 2*j+1
  · simp [he, h.mp he]
  · have hno : ¬ ((2*j+1)*p ≤ n ∧ n < (2*j+1+1)*p) := fun hi => he (h.mpr hi)
    simp [he, hno]

-- A relative error for unweighted prime log mass propagates unchanged
-- to the normalized odd block. z is the block's expected log mass.
theorem oddBlock_relative_error (n j : ℕ) (hn : 0 < n) (e : ℝ)
    (z : ℝ) (hz : ((2*j+1 : ℕ) : ℝ) * z / n = unitWeight j)
    (h : |blockPrimeLog n (2*j+1) - z| ≤ e * z) :
    |oddBlock n j - unitWeight j| ≤ e * unitWeight j := by
  let a : ℝ := ((2*j+1 : ℕ) : ℝ) / n
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hmain : unitWeight j = a * z := by rw [← hz]; dsimp [a]; ring
  rw [oddBlock_prime_log, hmain]
  have hid : ((2*j+1 : ℕ) : ℝ) * blockPrimeLog n (2*j+1) / n -
      a*z = a * (blockPrimeLog n (2*j+1) - z) := by dsimp [a]; ring
  rw [hid, abs_mul, abs_of_nonneg ha]
  calc
    a * |blockPrimeLog n (2*j+1) - z| ≤ a * (e*z) := mul_le_mul_of_nonneg_left h ha
    _ = e * (a*z) := by ring

theorem block_expected_mass (n j : ℕ) (hn : 0 < n) :
    ((2*j+1 : ℕ) : ℝ) * ((n:ℝ)/((2*(j:ℝ)+1)*(2*(j:ℝ)+2))) / n = unitWeight j := by
  unfold unitWeight
  push_cast
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hj : (0:ℝ) ≤ j := by positivity
  field_simp <;> first | ring | positivity | nlinarith

/- Alt aralık. Üs tek olduğunda iki bölümün pariteleri farklıdır.
Eşitlik durumları yarım kutunun doğru tarafında tutulur. -/
def oddBoxes (n p : ℕ) : Prop :=
  (p ≤ n % (2*p) ∧ n % (2*p^2) < p^2) ∨
  (n % (2*p) < p ∧ p^2 ≤ n % (2*p^2))

instance (n p : ℕ) : Decidable (oddBoxes n p) := by
  unfold oddBoxes
  infer_instance

theorem exponent_odd_boxes {n p : ℕ} (hp : p.Prime) (hc : n < p^3) :
    exponent n p % 2 = 1 ↔ oddBoxes n p := by
  have h₁ := parity_box n p hp.pos
  have h₂ := parity_box n (p^2) (pow_pos hp.pos 2)
  rw [exponent_above_cuberoot hp hc, Nat.add_mod]
  unfold oddBoxes
  have ha := Nat.mod_lt (n/p) (by decide : 0 < 2)
  have hb := Nat.mod_lt (n/p^2) (by decide : 0 < 2)
  omega

-- Magnitude error in replacing the exact exponent by n/p, keeping parity exact.
theorem exponent_approx_error {n p : ℕ} (hp : p.Prime) (hc : n < p^3) :
    |(exponent n p : ℝ) - (n:ℝ)/p| ≤ 1 + (n:ℝ)/(p:ℝ)^2 := by
  have h₁ := (quotient_block_ends (n:=n) (p:=p) (m:=n/p) hp.pos).mp rfl
  have h₂ := (quotient_block_ends (n:=n) (p:=p^2) (m:=n/p^2) (pow_pos hp.pos 2)).mp rfl
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ha : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ hpos).2 (by exact_mod_cast h₁.1)
  have hb : (n:ℝ)/p < ((n/p:ℕ):ℝ)+1 := (div_lt_iff₀ hpos).2 (by exact_mod_cast h₁.2)
  have hd : ((n/p^2:ℕ):ℝ) ≤ (n:ℝ)/(p:ℝ)^2 :=
    (le_div_iff₀ (pow_pos hpos 2)).2 (by exact_mod_cast h₂.1)
  have hf : (0:ℝ) ≤ ((n/p^2:ℕ):ℝ) := by positivity
  rw [exponent_above_cuberoot hp hc, Nat.cast_add]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- The finite lower sum, with the small-prime correction kept explicitly.
theorem low_boxes_sum (n b : ℕ) (y : ℝ)
    (hc : ∀ p ∈ primeSet n, b < p → (p:ℝ) ≤ y → n < p^3) :
    low n b y = ∑ p ∈ primeSet n,
      (if (p:ℝ) ≤ y then
         if p ≤ b then
           if exponent n p % 2 = 0 then 0 else Real.log (p:ℝ)
         else if oddBoxes n p then
           ((n/p + n/p^2 : ℕ) : ℝ) * Real.log (p:ℝ) else 0
       else 0) := by
  classical
  unfold low
  apply Finset.sum_congr rfl
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  by_cases hy : (p:ℝ) ≤ y
  · by_cases hb : p ≤ b
    · by_cases he : exponent n p % 2 = 0 <;> simp [hy, hb, weight, usedFactor, he]
    · have hc' := hc p hp (lt_of_not_ge hb) hy
      have hodd := exponent_odd_boxes hprime hc'
      by_cases he : exponent n p % 2 = 0
      · have hn : ¬ oddBoxes n p := fun h => by have hh := hodd.mpr h; omega
        simp [hy, hb, he, hn, weight, usedFactor]
      · have ho : exponent n p % 2 = 1 := by omega
        have hbox := hodd.mp ho
        simp only [hy, if_true, hb, if_false, hbox, weight, usedFactor, he, Nat.cast_pow, Real.log_pow]
        all_goals rw [exponent_above_cuberoot hprime hc']
  · simp [hy]

-- Combine the raw interval estimates with the finite block identities.
noncomputable def blockLength (n j : ℕ) : ℝ :=
  (n:ℝ)/((2*(j:ℝ)+1)*(2*(j:ℝ)+2))

theorem upper_from_interval_mass (e : ℕ → ℝ)
    (geom : ∀ t : ℝ, 1 < t → ∀ᶠ n : ℕ in atTop,
      0 < paperK n ∧ (⌊t*scale n⌋₊ : ℝ) ≤ yCut n (paperK n) ∧
      (n:ℝ) ≤ (yCut n (paperK n))^2)
    (mass : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (paperK n),
      |blockPrimeLog n (2*j+1) - blockLength n j| ≤ e n * blockLength n j)
    (total : Tendsto (fun n => e n * ((harmonic (paperK n):ℝ)/2)) atTop (𝓝 0)) :
    HighPrimeEstimate paperK := by
  refine high_step_for_paper e geom ?_ total
  filter_upwards [mass, eventually_ge_atTop (1:ℕ)] with n hm hn
  intro j hj
  exact oddBlock_relative_error n j (by omega) (e n) (blockLength n j)
    (block_expected_mass n j (by omega)) (hm j hj)

-- Difference of the two opposite half-box counts from half the total.
-- a and b are marginal counts and ab the joint count of the two lower halves.
theorem opposite_box_discrepancy (a b ab count E : ℝ)
    (ha : |a-count/2| ≤ E) (hb : |b-count/2| ≤ E)
    (hab : |ab-count/4| ≤ E) :
    |(a+b-2*ab)-count/2| ≤ 4*E := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hab₁, hab₂⟩ := abs_le.mp hab
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms upper_from_interval_mass
#print axioms opposite_box_discrepancy
#print axioms low_boxes_sum
#print axioms oddBlock_prime_log
#print axioms oddBlock_relative_error
#print axioms block_expected_mass
#print axioms exponent_odd_boxes
#print axioms exponent_approx_error

-- The harmonic main term amplifies a relative error by only one logarithm.
noncomputable def logK (n : ℕ) := Real.log (paperK n : ℝ)

theorem upper_total_log_error (C : ℝ) :
    Tendsto (fun n => (C * (logK n)⁻¹^2) * ((harmonic (paperK n):ℝ)/2))
      atTop (𝓝 0) := by
  have hk : Tendsto (fun n => (paperK n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp paperK_tendsto
  have hL : Tendsto logK atTop atTop := Real.tendsto_log_atTop.comp hk
  have hi : Tendsto (fun n => (logK n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hd : Tendsto (fun n => (harmonic (paperK n):ℝ) - logK n)
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp paperK_tendsto
  have hs : Tendsto (fun n => (C/2) * (((logK n)⁻¹)^2 *
      ((harmonic (paperK n):ℝ) - logK n) + (logK n)⁻¹)) atTop (𝓝 0) := by
    simpa using ((((hi.pow 2).mul hd).add hi).const_mul (C/2))
  apply hs.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  change (C/2) * (((logK n)⁻¹)^2 * ((harmonic (paperK n):ℝ) - logK n) +
    (logK n)⁻¹) = (C * (logK n)⁻¹^2) * ((harmonic (paperK n):ℝ)/2)
  field_simp [ne_of_gt hn] <;> ring

theorem upper_from_log_error (C : ℝ)
    (geom : ∀ t : ℝ, 1 < t → ∀ᶠ n : ℕ in atTop,
      0 < paperK n ∧ (⌊t*scale n⌋₊ : ℝ) ≤ yCut n (paperK n) ∧
      (n:ℝ) ≤ (yCut n (paperK n))^2)
    (mass : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (paperK n),
      |blockPrimeLog n (2*j+1) - blockLength n j| ≤
        (C * (logK n)⁻¹^2) * blockLength n j) : HighPrimeEstimate paperK :=
  upper_from_interval_mass _ geom mass (upper_total_log_error C)

-- For b < p ≤ b+r, summing 1/p² uses
-- 1/p² ≤ 1/(p-1) - 1/p. Filtering primes or parity can only reduce
-- the majorant, so f may vanish on any unwanted integers.
theorem lower_interval_sum_bound (b : ℕ) (hb : 0 < b) (N L : ℝ)
    (hN : 0 ≤ N) (hL : 0 ≤ L) (f : ℕ → ℝ) (r : ℕ)
    (hf : ∀ i < r, |f (b+i+1)| ≤ (1 + N / ((b+i+1:ℕ):ℝ)^2) * L) :
    |∑ i ∈ Finset.range r, f (b+i+1)| ≤
      ((r:ℝ) + N * (1/(b:ℝ) - 1/((b+r:ℕ):ℝ))) * L := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : (0:ℝ) < (b+r:ℕ) := by exact_mod_cast (show 0 < b+r by omega)
    have hq : (0:ℝ) < ((b+r:ℕ):ℝ)+1 := by linarith
    have step : 1 / (((b+r:ℕ):ℝ)+1)^2 ≤
        1/((b+r:ℕ):ℝ) - 1/(((b+r:ℕ):ℝ)+1) := by
      field_simp [ne_of_gt hp, ne_of_gt hq] <;> nlinarith
    have hi := ih (fun i hi => hf i (by omega))
    have hj := hf r (Nat.lt_succ_self r)
    have hstep := mul_le_mul_of_nonneg_left step hN
    rw [Finset.sum_range_succ]
    apply le_trans (abs_add_le _ _)
    apply le_trans (add_le_add hi hj)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hL
    push_cast at hstep ⊢
    simp only [div_eq_mul_inv, one_mul, add_assoc] at hstep ⊢
    linarith only [hstep]

noncomputable def lowerErrorTerm (n p : ℕ) : ℝ :=
  if p.Prime ∧ oddBoxes n p then
    ((exponent n p : ℝ) - (n:ℝ)/p) * Real.log p else 0

theorem lower_prime_sum_error (n b r : ℕ) (hb : 0 < b)
    (hc : ∀ p, b < p → p ≤ b+r → p.Prime → n < p^3) :
    |∑ i ∈ Finset.range r, lowerErrorTerm n (b+i+1)| ≤
      ((r:ℝ) + (n:ℝ) * (1/(b:ℝ) - 1/((b+r:ℕ):ℝ))) * Real.log (b+r:ℕ) := by
  have hbound : (1:ℝ) ≤ (b+r:ℕ) := by exact_mod_cast (show 1 ≤ b+r by omega)
  have hlog := Real.log_nonneg hbound
  apply lower_interval_sum_bound b hb _ _ (by positivity) hlog
  intro i hi
  let p := b+i+1
  have hbp : b < p := by dsimp [p]; omega
  have hpr : p ≤ b+r := by dsimp [p]; omega
  change |lowerErrorTerm n p| ≤ _
  by_cases h : p.Prime ∧ oddBoxes n p
  · have hplog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast h.1.one_le)
    have hle : Real.log (p:ℝ) ≤ Real.log (b+r:ℕ) :=
      Real.log_le_log (by exact_mod_cast h.1.pos) (by exact_mod_cast hpr)
    rw [lowerErrorTerm, if_pos h, abs_mul, abs_of_nonneg hplog]
    exact mul_le_mul (exponent_approx_error h.1 (hc p hbp hpr h.1)) hle hplog (by positivity)
  · rw [lowerErrorTerm, if_neg h, abs_zero]
    exact mul_nonneg (by positivity) hlog

theorem lower_normalized_error (n b r : ℕ) (hn : 0 < n) (hb : 0 < b)
    (hc : ∀ p, b < p → p ≤ b+r → p.Prime → n < p^3) :
    |(∑ i ∈ Finset.range r, lowerErrorTerm n (b+i+1))/(n:ℝ)| ≤
      ((r:ℝ)/(n:ℝ) + 1/(b:ℝ)) * Real.log (b+r:ℕ) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (b+r:ℕ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ b+r by omega))
  have htail : (0:ℝ) ≤ (1:ℝ)/((b+r:ℕ):ℝ) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  apply (lower_prime_sum_error n b r hb hc).trans
  calc
    _ ≤ ((r:ℝ) + (n:ℝ)*(1/(b:ℝ))) * Real.log (b+r:ℕ) := by
        apply mul_le_mul_of_nonneg_right _ hlog
        exact add_le_add (le_refl (r : ℝ))
          (mul_le_mul_of_nonneg_left (sub_le_self (1/(b:ℝ)) htail) hpos.le)
    _ = _ := by field_simp [ne_of_gt hpos] <;> ring

#print axioms lower_normalized_error
#print axioms upper_total_log_error
#print axioms upper_from_log_error
#print axioms lower_interval_sum_bound
#print axioms lower_prime_sum_error

end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

-- 05c: Y kesimi, sabit t için hem karekökü hem de taban kesimini aşar.
theorem paperK_geometry (t : ℝ) (ht : 1 < t) :
    ∀ᶠ n : ℕ in atTop,
      0 < paperK n ∧ (⌊t * scale n⌋₊ : ℝ) ≤ yCut n (paperK n) ∧
      (n : ℝ) ≤ (yCut n (paperK n))^2 := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hlim.eventually (eventually_ge_atTop (4*t)),
    paperK_tendsto.eventually (eventually_ge_atTop (1:ℕ)), eventually_ge_atTop (1:ℕ)]
    with n hlarge hk hn
  let v := (n:ℝ) ^ (1/4:ℝ)
  change 4*t ≤ v at hlarge
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hv : 1 ≤ v := by linarith
  have hv4 : v^4 = (n:ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hs : scale n ≤ v^2 := by
    unfold scale
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num
  have hk0 : (0:ℝ) < paperK n := by exact_mod_cast (show 0 < paperK n by omega)
  have hk2 : (paperK n : ℝ) ≤ 2*v := by
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0 (1/10:ℝ))
    have hpow : (n:ℝ)^(1/10:ℝ) ≤ v :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    unfold paperK
    linarith
  have hmul : (2*(paperK n:ℝ))*t ≤ v^2 := by
    calc
      _ ≤ (2*(2*v))*t := by gcongr
      _ = v*(4*t) := by ring
      _ ≤ v*v := mul_le_mul_of_nonneg_left hlarge (by linarith)
      _ = v^2 := by ring
  have hy : t*v^2 ≤ yCut n (paperK n) := by
    apply (le_div_iff₀ (show 0 < 2*(paperK n:ℝ) by positivity)).2
    calc
      _ = v^2 * ((2*(paperK n:ℝ))*t) := by ring
      _ ≤ v^2 * v^2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg v)
      _ = (n:ℝ) := by rw [← hv4]; ring
  have hy2 : v^2 ≤ yCut n (paperK n) :=
    le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg v)]) hy
  refine ⟨by omega, ?_, ?_⟩
  · have hs0 : 0 ≤ scale n := Real.rpow_nonneg hn0 _
    exact (Nat.floor_le (mul_nonneg (by linarith) hs0)).trans
      ((mul_le_mul_of_nonneg_left hs (by linarith)).trans hy)
  · calc
      (n:ℝ) = (v^2)^2 := by rw [← hv4]; ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg v) hy2 2

theorem upper_from_mass_alone (C : ℝ)
    (mass : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (paperK n),
      |blockPrimeLog n (2*j+1) - blockLength n j| ≤
        (C * (logK n)⁻¹^2) * blockLength n j) : HighPrimeEstimate paperK :=
  upper_from_log_error C paperK_geometry mass

-- İkinci bölüm q sabitken ilk yarım kutuyu q'nun paritesi seçer.
theorem odd_on_second_slice {n p q : ℕ} (hp : p.Prime) (hc : n < p^3)
    (hq : n / p^2 = q) :
    exponent n p % 2 = 1 ↔
      (if q % 2 = 0 then p ≤ n % (2*p) else n % (2*p) < p) := by
  rw [exponent_above_cuberoot hp hc, hq, Nat.add_mod]
  have hfirst := parity_box n p hp.pos
  have h1 := Nat.mod_lt (n/p) (by decide : 0 < 2)
  have h2 := Nat.mod_lt q (by decide : 0 < 2)
  split_ifs <;> omega

#print axioms paperK_geometry
#print axioms upper_from_mass_alone
#print axioms odd_on_second_slice
end AsalSecim

namespace AsalSecim

theorem theta_prefix_in (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hzn : z ≤ n) :
    Chebyshev.theta z = ∑ p ∈ primeSet n, if (p:ℝ) ≤ z then Real.log p else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE, ← Finset.sum_filter]
  have he : Nat.primesLE ⌊z⌋₊ = (primeSet n).filter (fun p : ℕ => (p:ℝ) ≤ z) := by
    ext p
    simp only [Nat.mem_primesLE, primeSet, Finset.mem_filter, Finset.mem_range,
      Nat.le_floor_iff hz]
    constructor
    · rintro ⟨hp, hprime⟩
      have hpn : p ≤ n := by exact_mod_cast hp.trans hzn
      exact ⟨⟨by omega, hprime⟩, hp⟩
    · exact fun h => ⟨h.2,h.1.2⟩
  rw [he]

theorem blockPrimeLog_eq_theta (n m : ℕ) (hm : 0 < m) :
    blockPrimeLog n m = Chebyshev.theta ((n:ℝ)/m) -
      Chebyshev.theta ((n:ℝ)/((m:ℝ)+1)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0:ℝ) ≤ n := by positivity
  have hm' : 0 < (m:ℝ)+1 := by linarith
  rw [theta_prefix_in n _ (by positivity) (div_le_self hn hm1),
    theta_prefix_in n _ (by positivity) (div_le_self hn (by linarith)),
    ← Finset.sum_sub_distrib]
  unfold blockPrimeLog
  apply Finset.sum_congr rfl
  intro p hp
  have ha : ((p:ℝ) ≤ (n:ℝ)/m) ↔ m*p ≤ n := by
    rw [le_div_iff₀ hm0, mul_comm]
    exact_mod_cast Iff.rfl
  have hb : ((p:ℝ) ≤ (n:ℝ)/((m:ℝ)+1)) ↔ (m+1)*p ≤ n := by
    rw [le_div_iff₀ hm', mul_comm]
    exact_mod_cast Iff.rfl
  simp only [ha, hb]
  have hmono : m*p ≤ (m+1)*p := by simp [Nat.add_mul]
  by_cases h : (m+1)*p ≤ n
  · simp [h, hmono.trans h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem theta_interval_from_psi {x h E : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h)
    (herr : |Chebyshev.psi (x+h) - Chebyshev.psi x - h| ≤ E) :
    |Chebyshev.theta (x+h) - Chebyshev.theta x - h| ≤
      E + 2 * Real.sqrt (x+h) * Real.log (x+h) + 2 * Real.sqrt x * Real.log x := by
  have hl := abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)
  have hr := abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (show 1 ≤ x+h by linarith))
  obtain ⟨hl₁, hl₂⟩ := hl
  obtain ⟨hr₁, hr₂⟩ := hr
  obtain ⟨he₁, he₂⟩ := abs_le.mp herr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms blockPrimeLog_eq_theta
#print axioms theta_interval_from_psi
end AsalSecim

namespace AsalSecim

-- Abel toplamı kapalı sağ ucu ve açık sol ucu aynen korur.
theorem abel_on_slice (D w : ℕ → ℝ) (b r : ℕ) :
    (∑ i ∈ Finset.range r, (D (b+i+1) - D (b+i)) * w (b+i+1)) =
      D (b+r)*w (b+r) - D b*w b +
      ∑ i ∈ Finset.range r, D (b+i)*(w (b+i)-w (b+i+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Finset.sum_range_succ, ih, Nat.add_succ]
    ring

#print axioms abel_on_slice
end AsalSecim

namespace AsalSecim
open scoped BigOperators
-- A cumulative discrepancy bounded by M gives a weighted interval error
-- at most 2 M w(b), including both endpoints in the summation-by-parts formula.
theorem abel_slice_oscillation (D w : ℕ → ℝ) (b r : ℕ) (M : ℝ)
    (hD : ∀ k, b ≤ k → k ≤ b+r → |D k| ≤ M)
    (hw : ∀ k, b ≤ k → k ≤ b+r → 0 ≤ w k)
    (hm : ∀ k, b ≤ k → k < b+r → w (k+1) ≤ w k) :
    |∑ i ∈ Finset.range r, (D (b+i+1)-D (b+i))*w (b+i+1)| ≤ 2*M*w b := by
  rw [abel_on_slice]
  have hp (k : ℕ) (hl : b ≤ k) (hr : k ≤ b+r) :
      |D k * w k| ≤ M * w k := by
    rw [abs_mul, abs_of_nonneg (hw k hl hr)]
    exact mul_le_mul_of_nonneg_right (hD k hl hr) (hw k hl hr)
  have htel (s : ℕ) : ∑ i ∈ Finset.range s, M*(w (b+i)-w (b+i+1)) =
      M*(w b-w (b+s)) := by
    induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, ih]; simp only [Nat.add_succ]; ring
  have hsum : |∑ i ∈ Finset.range r, D (b+i)*(w (b+i)-w (b+i+1))| ≤
      M*(w b-w (b+r)) := by
    rw [← htel]
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hnon := sub_nonneg.mpr (hm (b+i) (by omega) (by omega))
    rw [abs_mul, abs_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_right (hD _ (by omega) (by omega)) hnon
  have htri (x y : ℝ) : |x-y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  have hend := (htri (D (b+r)*w (b+r)) (D b*w b)).trans
    (add_le_add (hp _ (by omega) (by omega)) (hp b (by omega) (by omega)))
  exact (abs_add_le ..).trans ((add_le_add hend hsum).trans (by linarith only))

noncomputable def logPrimeWeight (k : ℕ) : ℝ := Real.log (k:ℝ) / k

theorem dyadic_log_weight_discrepancy (D : ℕ → ℝ) (b r : ℕ) (E : ℝ)
    (hb : Real.exp 1 ≤ (b:ℝ)) (hr : r ≤ b) (hE : 0 ≤ E)
    (hd : ∀ k, b ≤ k → k ≤ b+r → |D k| ≤ E*(k:ℝ)) :
    |∑ i ∈ Finset.range r, (D (b+i+1)-D (b+i))*logPrimeWeight (b+i+1)| ≤
      4*E*Real.log (b:ℝ) := by
  have hb0 : 0 < (b:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hb
  have ha (k : ℕ) (hk : b ≤ k) : Real.exp 1 ≤ (k:ℝ) :=
    hb.trans (by exact_mod_cast hk)
  apply (abel_slice_oscillation D logPrimeWeight b r (E*(2*(b:ℝ))) ?_ ?_ ?_).trans
  · unfold logPrimeWeight
    apply le_of_eq
    field_simp
    ring
  · intro k hk hk'
    exact (hd k hk hk').trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show k ≤ 2*b by omega)) hE)
  · intro k hk _
    exact div_nonneg (Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans (ha k hk)))
      (Nat.cast_nonneg _)
  · intro k hk _
    apply Real.log_div_self_antitoneOn (ha _ hk) (ha _ (by omega))
    exact_mod_cast Nat.le_succ k

#print axioms abel_slice_oscillation
#print axioms dyadic_log_weight_discrepancy
end AsalSecim

namespace AsalSecim
theorem sander_half_box (n d : ℕ) (hd : 0 < d) :
    Int.fract (((n:ℝ)/2)/d) < 1/2 ↔ n % (2*d) < d := by
  have he : ((n:ℝ)/2)/d = (n:ℝ)/((2*d:ℕ):ℝ) := by push_cast; ring
  rw [he, Int.fract_div_natCast_eq_div_natCast_mod,
    div_lt_iff₀ (by exact_mod_cast (show 0 < 2*d by omega) : (0:ℝ) < (2*d:ℕ))]
  push_cast
  ring_nf
  exact_mod_cast Iff.rfl

theorem odd_boxes_sander_iff (n p : ℕ) (hp : 0 < p) :
    oddBoxes n p ↔
      ((¬ Int.fract (((n:ℝ)/2)/p) < 1/2) ∧ Int.fract (((n:ℝ)/2)/(p:ℝ)^2) < 1/2) ∨
      (Int.fract (((n:ℝ)/2)/p) < 1/2 ∧ ¬ Int.fract (((n:ℝ)/2)/(p:ℝ)^2) < 1/2) := by
  rw [← Nat.cast_pow, sander_half_box n p hp, sander_half_box n (p^2) (pow_pos hp 2)]
  simp only [not_lt, oddBoxes]

#print axioms sander_half_box
#print axioms odd_boxes_sander_iff
end AsalSecim

namespace AsalSecim
open scoped BigOperators
noncomputable def primeBoxCount (P : ℕ → Prop) (k : ℕ) : ℝ := by
  classical
  exact Nat.cast (R := ℝ) (((Finset.range (k+1)).filter fun p => p.Prime ∧ P p).card)

noncomputable def boxExcess (P : ℕ → Prop) (k : ℕ) : ℝ :=
  primeBoxCount P k - primeBoxCount (fun _ => True) k / 2

noncomputable def centeredPrime (P : ℕ → Prop) (p : ℕ) : ℝ := by
  classical
  exact if p.Prime then (if P p then 1 else 0) - 1/2 else 0

theorem primeBoxCount_step (P : ℕ → Prop) (k : ℕ) [DecidablePred P] :
    primeBoxCount P (k+1) = primeBoxCount P k +
      (if (k+1).Prime ∧ P (k+1) then 1 else 0) := by
  classical
  unfold primeBoxCount
  rw [Finset.range_add_one (n := k+1)]
  by_cases h : (k+1).Prime ∧ P (k+1) <;> simp [Finset.filter_insert, h]

theorem boxExcess_step (P : ℕ → Prop) (k : ℕ) :
    boxExcess P (k+1) - boxExcess P k = centeredPrime P (k+1) := by
  classical
  unfold boxExcess centeredPrime
  rw [primeBoxCount_step, primeBoxCount_step]
  by_cases h : (k+1).Prime <;> by_cases h' : P (k+1) <;> simp [h,h'] <;> ring

-- The two marginal boxes and their intersection count the opposite boxes exactly.
theorem box_count_xor (P Q : ℕ → Prop) (k : ℕ) :
    primeBoxCount (fun p => (¬P p ∧ Q p) ∨ (P p ∧ ¬Q p)) k =
      primeBoxCount P k + primeBoxCount Q k - 2*primeBoxCount (fun p => P p ∧ Q p) k := by
  classical
  induction k with
  | zero => simp [primeBoxCount, Finset.range_one, Finset.filter_singleton, Nat.not_prime_zero]
  | succ k ih =>
    simp only [primeBoxCount_step, ih]
    by_cases hp : (k+1).Prime <;> by_cases ha : P (k+1) <;> by_cases hb : Q (k+1) <;>
      simp [hp,ha,hb] <;> ring

theorem opposite_excess_from_counts (P Q : ℕ → Prop) (k : ℕ) (E : ℝ)
    (hP : |boxExcess P k| ≤ E) (hQ : |boxExcess Q k| ≤ E)
    (hPQ : |primeBoxCount (fun p => P p ∧ Q p) k -
      primeBoxCount (fun _ => True) k / 4| ≤ E) :
    |boxExcess (fun p => (¬P p ∧ Q p) ∨ (P p ∧ ¬Q p)) k| ≤ 4*E := by
  unfold boxExcess
  rw [box_count_xor]
  exact opposite_box_discrepancy _ _ _ _ _ hP hQ hPQ

theorem weighted_prime_box (P : ℕ → Prop) (b r : ℕ) (E : ℝ)
    (hb : Real.exp 1 ≤ (b:ℝ)) (hr : r ≤ b) (hE : 0 ≤ E)
    (hd : ∀ k, b ≤ k → k ≤ b+r → |boxExcess P k| ≤ E*(k:ℝ)) :
    |∑ i ∈ Finset.range r, centeredPrime P (b+i+1)*logPrimeWeight (b+i+1)| ≤
      4*E*Real.log (b:ℝ) := by
  simpa only [boxExcess_step] using dyadic_log_weight_discrepancy (boxExcess P) b r E hb hr hE hd

-- On a fixed second-quotient slice the entire centered weight has a single sign.
theorem centered_slice_sign (n p q : ℕ) (hc : n < p^3) (hq : n / p^2 = q) :
    centeredPrime (fun k => exponent n k % 2 = 1) p =
      (if q % 2 = 0 then -1 else 1) *
      centeredPrime (fun k => n % (2*k) < k) p := by
  classical
  by_cases hp : p.Prime
  · have hx := odd_on_second_slice hp hc hq
    unfold centeredPrime
    simp only [hp, ite_true, hx]
    by_cases he : q % 2 = 0 <;> by_cases hl : n % (2*p) < p <;>
      simp [he, hl, show (p ≤ n % (2*p)) ↔ ¬ n % (2*p) < p by omega] <;> norm_num
  · simp [centeredPrime,hp]

#print axioms primeBoxCount_step
#print axioms boxExcess_step
#print axioms box_count_xor
#print axioms opposite_excess_from_counts
#print axioms weighted_prime_box
#print axioms centered_slice_sign
end AsalSecim

namespace AsalSecim
open scoped BigOperators

-- With a linear envelope no subdivision into doubling intervals is needed.
theorem abel_linear_envelope (D w : ℕ → ℝ) (b r : ℕ) (E : ℝ)
    (hD : ∀ k, b ≤ k → k ≤ b+r → |D k| ≤ E*(k:ℝ))
    (hw : ∀ k, b ≤ k → k ≤ b+r → 0 ≤ w k)
    (hm : ∀ k, b ≤ k → k < b+r → w (k+1) ≤ w k) :
    |∑ i ∈ Finset.range r, (D (b+i+1)-D (b+i))*w (b+i+1)| ≤
      E * (2*(b:ℝ)*w b + ∑ i ∈ Finset.range r, w (b+i+1)) := by
  let F (k : ℕ) := E*(k:ℝ)
  have aux (k : ℕ) (hl : b ≤ k) (hr : k ≤ b+r) (u : ℝ) (hu : 0 ≤ u) :
      |D k*u| ≤ F k*u := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_right (hD _ hl hr) hu
  have hs : |∑ i ∈ Finset.range r, D (b+i)*(w (b+i)-w (b+i+1))| ≤
      ∑ i ∈ Finset.range r, F (b+i)*(w (b+i)-w (b+i+1)) := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact aux _ (by omega) (by omega) _ (sub_nonneg.mpr (hm _ (by omega) (by omega)))
  have ha := aux (b+r) (by omega) (by omega) _ (hw (b+r) (by omega) (by omega))
  have hb := aux b (by omega) (by omega) _ (hw b (by omega) (by omega))
  have htri (x y : ℝ) : |x-y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  have hbd := (htri (D (b+r)*w (b+r)) (D b*w b)).trans (add_le_add ha hb)
  rw [abel_on_slice]
  apply (abs_add_le ..).trans ((add_le_add hbd hs).trans ?_)
  have hstep (k : ℕ) : F (k+1)-F k = E := by simp [F]; ring
  have heq := abel_on_slice F w b r
  simp only [hstep, ← Finset.mul_sum] at heq
  change _ ≤ E*(2*(b:ℝ)*w b + _)
  have hFb : F b = E*(b:ℝ) := rfl
  rw [hFb] at heq ⊢
  linarith only [heq]

theorem prime_box_full_interval (P : ℕ → Prop) (b r : ℕ) (E : ℝ)
    (hb : Real.exp 1 ≤ (b:ℝ))
    (hD : ∀ k, b ≤ k → k ≤ b+r → |boxExcess P k| ≤ E*(k:ℝ)) :
    |∑ i ∈ Finset.range r, centeredPrime P (b+i+1)*logPrimeWeight (b+i+1)| ≤
      E*(2*Real.log (b:ℝ) + ∑ i ∈ Finset.range r, logPrimeWeight (b+i+1)) := by
  have hb0 := (Real.exp_pos 1).trans_le hb
  have hlog (k : ℕ) (hk : b ≤ k) : Real.exp 1 ≤ (k:ℝ) := hb.trans (by exact_mod_cast hk)
  have hcancel : 2*(b:ℝ)*logPrimeWeight b = 2*Real.log (b:ℝ) := by
    unfold logPrimeWeight
    field_simp
  have h := abel_linear_envelope (boxExcess P) logPrimeWeight b r E hD
    (fun k hk _ => div_nonneg (Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans
      (hlog k hk))) (Nat.cast_nonneg _))
    (fun k hk _ => Real.log_div_self_antitoneOn (hlog _ hk) (hlog _ (by omega))
      (by exact_mod_cast Nat.le_succ k))
  simpa only [boxExcess_step, hcancel] using h

#print axioms abel_linear_envelope
#print axioms prime_box_full_interval
end AsalSecim

namespace AsalSecim
theorem prime_box_log_squared (P : ℕ → Prop) (b r N : ℕ) (E : ℝ)
    (hb : Real.exp 1 ≤ (b:ℝ)) (hr : b+r ≤ N) (hE : 0 ≤ E)
    (hD : ∀ k, b ≤ k → k ≤ b+r → |boxExcess P k| ≤ E*(k:ℝ)) :
    |∑ i ∈ Finset.range r, centeredPrime P (b+i+1)*logPrimeWeight (b+i+1)| ≤
      E*(Real.log N)*(3+Real.log N) := by
  have hb0 := (Real.exp_pos 1).trans_le hb
  have hbN : (b:ℝ) ≤ N := by exact_mod_cast (show b ≤ N by omega)
  have hL := Real.log_nonneg (((Real.one_le_exp (by norm_num)).trans hb).trans hbN)
  have hsum : (∑ i ∈ Finset.range r, logPrimeWeight (b+i+1)) ≤
      Real.log N * (harmonic r : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold logPrimeWeight
    rw [← div_eq_mul_inv]
    apply div_le_div₀ hL (Real.log_le_log (by positivity) (by exact_mod_cast (show b+i+1 ≤ N by omega)))
        (by positivity) (by exact_mod_cast (show i+1 ≤ b+i+1 by omega))
  have hH : (harmonic r : ℝ) ≤ 1 + Real.log N := by
    cases r with
    | zero => simp; linarith
    | succ r =>
      have hh : Real.log ((r+1:ℕ):ℝ) ≤ Real.log (N:ℝ) := Real.log_le_log
        (by positivity) (by exact_mod_cast (show r+1 ≤ N by omega))
      linarith only [harmonic_le_one_add_log (r+1), hh]
  apply (prime_box_full_interval P b r E hb hD).trans
  calc
    _ ≤ E*(2*Real.log N + Real.log N*(1+Real.log N)) := by
      apply mul_le_mul_of_nonneg_left _ hE
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hb0 hbN) (by norm_num))
        (hsum.trans (mul_le_mul_of_nonneg_left hH hL))
    _ = _ := by ring

#print axioms prime_box_log_squared
end AsalSecim

namespace AsalSecim
open scoped BigOperators

theorem weighted_fixed_quotient (n q b r N : ℕ) (E : ℝ)
    (hb : Real.exp 1 ≤ (b:ℝ)) (hr : b+r ≤ N) (hE : 0 ≤ E)
    (hc : ∀ p, b < p → p ≤ b+r → n < p^3)
    (hq : ∀ p, b < p → p ≤ b+r → n / p^2 = q)
    (hD : ∀ k, b ≤ k → k ≤ b+r →
      |boxExcess (fun p => n % (2*p) < p) k| ≤ E*(k:ℝ)) :
    |∑ i ∈ Finset.range r, centeredPrime (fun p => exponent n p % 2 = 1)
      (b+i+1)*logPrimeWeight (b+i+1)| ≤ E*Real.log N*(3+Real.log N) := by
  let s : ℝ := if q%2 = 0 then -1 else 1
  have hs : |s| = 1 := by dsimp [s]; split <;> norm_num
  have heq : (∑ i ∈ Finset.range r, centeredPrime (fun p => exponent n p % 2 = 1)
      (b+i+1)*logPrimeWeight (b+i+1)) = s *
      ∑ i ∈ Finset.range r, centeredPrime (fun p => n % (2*p) < p) (b+i+1) *
        logPrimeWeight (b+i+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [centered_slice_sign n _ q (hc _ (by omega) (by omega)) (hq _ (by omega) (by omega))]
    exact mul_assoc _ _ _
  rw [heq, abs_mul, hs, one_mul]
  exact prime_box_log_squared _ b r N E hb hr hE hD

-- Consecutive half-open integer intervals concatenate even when an interval is empty.
theorem join_slice_errors (f : ℕ → ℝ) (a : ℕ → ℕ) (m : ℕ) (E : ℝ)
    (ha : ∀ j < m, a j ≤ a (j+1))
    (h : ∀ j < m, |∑ i ∈ Finset.range (a (j+1)-a j), f (a j+i+1)| ≤ E) :
    |∑ i ∈ Finset.range (a m-a 0), f (a 0+i+1)| ≤ (m:ℝ)*E := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : a 0 ≤ a m := by
      have hmono : ∀ j, j ≤ m → a 0 ≤ a j := by
        intro j
        induction j with
        | zero => simp
        | succ j hj =>
          intro hj'
          exact (hj (by omega)).trans (ha j (by omega))
      exact hmono m le_rfl
    have hsplit : a (m+1)-a 0 = (a m-a 0)+(a (m+1)-a m) := by
      have := ha m (by omega)
      omega
    rw [hsplit, Finset.sum_range_add]
    have hshift (i : ℕ) : a 0 + (a m - a 0 + i) + 1 = a m+i+1 := by omega
    simp only [hshift]
    have hi := ih (fun j hj => ha j (by omega)) (fun j hj => h j (by omega))
    exact (abs_add_le ..).trans ((add_le_add hi (h m (by omega))).trans (by push_cast; linarith))

#print axioms weighted_fixed_quotient
#print axioms join_slice_errors
end AsalSecim

namespace AsalSecim

-- Right endpoint of {p ∈ (L,R] | q ≤ n/p²}, with the empty interval encoded by L.
def quotientEnd (n L R : ℕ) : ℕ → ℕ
  | 0 => R
  | q+1 => max L (min R (n / (q+1)).sqrt)

theorem le_quotientEnd_iff {n L R p q : ℕ} (hL : L < p) (hR : p ≤ R) :
    p ≤ quotientEnd n L R q ↔ q ≤ n / p^2 := by
  cases q with
  | zero => simp [quotientEnd, hR]
  | succ q =>
    simp only [quotientEnd, le_max_iff, not_le_of_gt hL, false_or, le_min_iff,
      hR, true_and, Nat.le_sqrt', Nat.le_div_iff_mul_le (Nat.succ_pos q),
      Nat.le_div_iff_mul_le (pow_pos (show 0 < p by omega) 2)]
    constructor <;> intro h <;> simpa only [Nat.mul_comm] using h

theorem quotient_slice_iff {n L R p q : ℕ} (hL : L < p) (hR : p ≤ R) :
    quotientEnd n L R (q+1) < p ∧ p ≤ quotientEnd n L R q ↔ n / p^2 = q := by
  rw [← not_le, le_quotientEnd_iff hL hR, le_quotientEnd_iff hL hR]
  omega

theorem quotientEnd_bounds (n L R q : ℕ) (h : L ≤ R) :
    L ≤ quotientEnd n L R q ∧ quotientEnd n L R q ≤ R := by
  cases q with
  | zero => exact ⟨h, le_rfl⟩
  | succ q => exact ⟨le_max_left .., max_le h (min_le_left ..)⟩

theorem quotientEnd_decreasing (n L R q : ℕ) (h : L ≤ R) :
    quotientEnd n L R (q+1) ≤ quotientEnd n L R q := by
  by_contra! H
  let p := quotientEnd n L R (q+1)
  have hp : L < p := lt_of_le_of_lt (quotientEnd_bounds n L R q h).1 H
  have hr : p ≤ R := (quotientEnd_bounds n L R (q+1) h).2
  have hq := (le_quotientEnd_iff (n:=n) (q:=q+1) hp hr).mp le_rfl
  exact (not_le_of_gt H) ((le_quotientEnd_iff hp hr).mpr (Nat.le_of_succ_le hq))

theorem quotientEnd_last (n L R : ℕ) (h : L ≤ R) :
    quotientEnd n L R (n / (L+1)^2 + 1) = L := by
  apply le_antisymm _ (quotientEnd_bounds _ _ _ _ h).1
  by_contra! H
  have hr : L+1 ≤ R := (Nat.succ_le_of_lt H).trans (quotientEnd_bounds _ _ _ _ h).2
  have hx := (le_quotientEnd_iff (n:=n) (q:=n/(L+1)^2+1)
    (Nat.lt_succ_self L) hr).mp (Nat.succ_le_of_lt H)
  exact Nat.not_succ_le_self _ hx

#print axioms quotient_slice_iff
#print axioms quotientEnd_decreasing
#print axioms quotientEnd_last
end AsalSecim

namespace AsalSecim
open scoped BigOperators

-- All constant-quotient slices combined, including q = 0 and empty slices.
theorem weighted_all_quotients (n L R N : ℕ) (E : ℝ) (hLR : L ≤ R)
    (hb : Real.exp 1 ≤ (L:ℝ)) (hr : R ≤ N) (hE : 0 ≤ E)
    (hc : ∀ p, L < p → p ≤ R → n < p^3)
    (hD : ∀ k, L ≤ k → k ≤ R → |boxExcess (fun p => n % (2*p) < p) k| ≤ E*(k:ℝ)) :
    |∑ i ∈ Finset.range (R-L), centeredPrime (fun p => exponent n p % 2 = 1)
      (L+i+1)*logPrimeWeight (L+i+1)| ≤
      ((n/(L+1)^2+1 : ℕ):ℝ)*(E*Real.log N*(3+Real.log N)) := by
  let m := n/(L+1)^2+1
  let a (j : ℕ) := quotientEnd n L R (m-j)
  have ha0 : a 0 = L := by simpa [a,m] using quotientEnd_last n L R hLR
  have ham : a m = R := by simp [a,quotientEnd]
  have ha (j : ℕ) (hj : j < m) : a j ≤ a (j+1) := by
    have hidx : m-j = (m-(j+1))+1 := by omega
    simpa only [a,hidx] using quotientEnd_decreasing n L R (m-(j+1)) hLR
  let f (p : ℕ) := centeredPrime (fun k => exponent n k % 2 = 1) p * logPrimeWeight p
  have hs (j : ℕ) (hj : j < m) :
      |∑ i ∈ Finset.range (a (j+1)-a j), f (a j+i+1)| ≤ E*Real.log N*(3+Real.log N) := by
    let q := m-(j+1)
    have hidx : m-j=q+1 := by dsimp [q]; omega
    have hl : L ≤ a j := (quotientEnd_bounds n L R _ hLR).1
    have hu : a (j+1) ≤ R := (quotientEnd_bounds n L R _ hLR).2
    have hlen : a j + (a (j+1)-a j) = a (j+1) := by have := ha j hj; omega
    apply weighted_fixed_quotient n q (a j) _ N E (hb.trans (by exact_mod_cast hl))
      (hlen.le.trans (hu.trans hr)) hE
    · intro p hp hp'
      exact hc p (hl.trans_lt hp) (by omega)
    · intro p hp hp'
      apply (quotient_slice_iff (n:=n) (q:=q) (hl.trans_lt hp) (show p ≤ R by omega)).mp
      have hh : p ≤ a (j+1) := by omega
      exact ⟨by simpa only [a,hidx] using hp, hh⟩
    · intro k hk hk'
      exact hD k (hl.trans hk) (by omega)
  simpa only [ha0,ham,f,m] using join_slice_errors f a m _ ha hs

#print axioms weighted_all_quotients
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology BigOperators

noncomputable def sliceStart (n : ℕ) (δ : ℝ) := ⌊(n:ℝ)^(1/2-δ)⌋₊
noncomputable def sliceEnd (n : ℕ) := ⌊yCut n (paperK n)⌋₊
noncomputable def parityWindow (n L R : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (R-L), centeredPrime (fun p => exponent n p % 2 = 1)
    (L+i+1)*logPrimeWeight (L+i+1)

theorem quotient_count_power_bound (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) :
    ((n / (sliceStart n δ + 1)^2 + 1 : ℕ) : ℝ) ≤ 1 + (n:ℝ)^(2*δ) := by
  let x := (n:ℝ)
  let u := x ^ (1/2-δ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < n by omega)
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hL : u ≤ ((sliceStart n δ:ℝ)+1) := (Nat.lt_floor_add_one u).le
  have hsq : u^2 ≤ ((sliceStart n δ:ℝ)+1)^2 := pow_le_pow_left₀ hu.le hL 2
  have he : x = x^(2*δ)*u^2 := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    norm_num
    ring_nf
    simp
  have hd : ((n / (sliceStart n δ+1)^2 : ℕ):ℝ) ≤ x^(2*δ) := by
    apply Nat.cast_div_le.trans
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      x = x^(2*δ)*u^2 := he
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx.le _)
  push_cast
  linarith only [hd]

theorem log_power_error_zero (a C : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^(-a)*Real.log n*(3+Real.log n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp hn
  have h2 := (isLittleO_log_rpow_rpow_atTop 2 ha).tendsto_div_nhds_zero.comp hn
  have h : Tendsto (fun n : ℕ => C*(3*(Real.log n/(n:ℝ)^a) +
      (Real.log n)^2/(n:ℝ)^a)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((h1.const_mul 3).add h2).const_mul C
  apply h.congr'
  filter_upwards with n
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  ring

theorem quotient_budget_zero (δ η C : ℝ) (hδ : 0 ≤ δ) (hη : 2*δ < η) :
    Tendsto (fun n : ℕ => (1+(n:ℝ)^(2*δ))*
      (C*(n:ℝ)^(-η)*Real.log n*(3+Real.log n))) atTop (𝓝 0) := by
  have ha := log_power_error_zero η C (by linarith)
  have hb := log_power_error_zero (η-2*δ) C (by linarith)
  apply (show Tendsto _ atTop (𝓝 (0:ℝ)) from (by simpa using ha.add hb)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ)^(2*δ-η) = (n:ℝ)^(2*δ)*(n:ℝ)^(-η) := by
    rw [← Real.rpow_add hx]
    congr 1
  rw [he]
  ring

theorem slice_geometry (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ < 1/6) :
    ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (sliceStart n δ:ℝ) ∧
      sliceStart n δ ≤ sliceEnd n ∧ sliceEnd n ≤ n ∧
      ∀ p : ℕ, sliceStart n δ < p → n < p^3 := by
  have hu := (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (show 0 < 1/2-δ by linarith)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)))
  have hL : Tendsto (fun n => (sliceStart n δ:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  filter_upwards [hL.eventually (eventually_ge_atTop (Real.exp 1)),
    paperK_geometry 2 (by norm_num), eventually_ge_atTop (1:ℕ)] with n he hg hn
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ (n:ℝ) := by positivity
  have hy : 0 ≤ yCut n (paperK n) := by unfold yCut; positivity
  have hu2 : ((n:ℝ)^(1/2-δ))^2 ≤ (n:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    calc
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
      _ = _ := Real.rpow_one _
  have hcut : (n:ℝ)^(1/2-δ) ≤ yCut n (paperK n) := by nlinarith [hg.2.2]
  have hk : (1:ℝ) ≤ paperK n := by exact_mod_cast (show 1 ≤ paperK n from hg.1)
  refine ⟨he, Nat.floor_mono hcut, ?_, ?_⟩
  · apply Nat.floor_le_of_le
    exact div_le_self hx0 (by linarith : 1 ≤ 2*(paperK n:ℝ))
  · intro p hp
    have hp' : (n:ℝ)^(1/2-δ) < p := Nat.lt_of_floor_lt hp
    have hc : (n:ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(1/2-δ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hcube : ((n:ℝ)^(1/3:ℝ))^3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      norm_num
    have hlt := pow_lt_pow_left₀ (hc.trans_lt hp') (Real.rpow_nonneg hx0 _) (by decide : 3 ≠ 0)
    rw [hcube] at hlt
    exact_mod_cast hlt

theorem upper_slice_parity_zero (δ η C : ℝ) (hd : 0 ≤ δ) (hd' : δ < 1/6)
    (hs : 2*δ < η) (hC : 0 ≤ C)
    (hD : ∀ᶠ n : ℕ in atTop, ∀ k, sliceStart n δ ≤ k → k ≤ sliceEnd n →
      |boxExcess (fun p => n % (2*p) < p) k| ≤ C*(n:ℝ)^(-η)*(k:ℝ)) :
    Tendsto (fun n => parityWindow n (sliceStart n δ) (sliceEnd n)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [hD, slice_geometry δ hd hd', eventually_ge_atTop (1:ℕ),
    (tendsto_order.mp (quotient_budget_zero δ η C hd hs)).2 ε hε] with n hD' hg hn hsmall
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hE := mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg n) (-η))
  have hb := weighted_all_quotients n _ _ n _ hg.2.1 hg.1 hg.2.2.1 hE
    (fun p hp _ => hg.2.2.2 p hp) hD'
  rw [Real.dist_eq, sub_zero]
  exact hb.trans_lt ((mul_le_mul_of_nonneg_right (quotient_count_power_bound n hn δ)
    (mul_nonneg (mul_nonneg hE hlog) (by linarith))).trans_lt hsmall)

#print axioms quotient_count_power_bound
#print axioms log_power_error_zero
#print axioms quotient_budget_zero
#print axioms slice_geometry
#print axioms upper_slice_parity_zero
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology BigOperators

def firstHalf (n p : ℕ) := n % (2*p) < p
def secondHalf (n p : ℕ) := n % (2*p^2) < p^2

def twoBoxBounds (n k : ℕ) (E : ℝ) : Prop :=
  |boxExcess (firstHalf n) k| ≤ E ∧ |boxExcess (secondHalf n) k| ≤ E ∧
  |primeBoxCount (fun p => firstHalf n p ∧ secondHalf n p) k -
      primeBoxCount (fun _ => True) k/4| ≤ E

theorem weighted_two_boxes (n b L : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hb : Real.exp 1 ≤ (b:ℝ)) (hL : b ≤ L) (hN : L ≤ n)
    (hc : ∀ p : ℕ, b < p → n < p^3)
    (hD : ∀ k, b ≤ k → k ≤ L → twoBoxBounds n k (E*(k:ℝ))) :
    |parityWindow n b L| ≤ (4*E)*Real.log n*(3+Real.log n) := by
  let P (p : ℕ) := (¬firstHalf n p ∧ secondHalf n p) ∨ (firstHalf n p ∧ ¬secondHalf n p)
  have heq : parityWindow n b L = ∑ i ∈ Finset.range (L-b),
      centeredPrime P (b+i+1)*logPrimeWeight (b+i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    let p := b+i+1
    by_cases hp : p.Prime
    · have he : exponent n p % 2 = 1 ↔ P p := by
        rw [exponent_odd_boxes hp (hc _ (by dsimp [p]; omega))]
        simp [P, oddBoxes, firstHalf, secondHalf, not_lt]
      change centeredPrime _ p * _ = centeredPrime P p * _
      by_cases hh : P p
      · simp [centeredPrime, hp, hh, he.mpr hh]
      · have hne : ¬ exponent n p % 2 = 1 := he.not.mpr hh
        simp only [centeredPrime, hp, ite_true, if_neg hh, if_neg hne]
    · change centeredPrime _ p * _ = centeredPrime P p * _
      simp [centeredPrime, hp]
  rw [heq]
  apply prime_box_log_squared P b (L-b) n (4*E) hb (by omega) (by positivity)
  intro k h1 h2
  obtain ⟨ha,hb,hc⟩ := hD k h1 (by omega)
  simpa only [P, mul_assoc] using opposite_excess_from_counts _ _ k _ ha hb hc

theorem parityWindow_join (n b L R : ℕ) (h1 : b ≤ L) (h2 : L ≤ R) :
    parityWindow n b R = parityWindow n b L + parityWindow n L R := by
  unfold parityWindow
  have h : R-b = (L-b)+(R-L) := by omega
  rw [h, Finset.sum_range_add]
  have shift (i : ℕ) : b+(L-b+i)+1=L+i+1 := by omega
  simp only [shift]

noncomputable def baseCut (n : ℕ) (t : ℝ) := ⌊t*scale n⌋₊

theorem base_geometry (t δ : ℝ) (ht : 1 < t) (hd : δ < 1/6) :
    ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (baseCut n t:ℝ) ∧
      baseCut n t ≤ sliceStart n δ ∧ ∀ p : ℕ, baseCut n t < p → n < p^3 := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto scale atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp hn
  have ht0 : 0 < t := by linarith
  have hbase : Tendsto (fun n => (baseCut n t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (hs.const_mul_atTop ht0))
  have hu := (tendsto_rpow_atTop (show 0 < 1/6-δ by linarith)).comp hn
  filter_upwards [hbase.eventually (eventually_ge_atTop (Real.exp 1)),
    hu.eventually (eventually_ge_atTop t), eventually_gt_atTop (0:ℕ)] with n he hbig hn'
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hs0 : 0 ≤ scale n := Real.rpow_nonneg hx.le _
  have hmul : t*scale n ≤ (n:ℝ)^(1/2-δ) := by
    calc
      _ ≤ (n:ℝ)^(1/6-δ)*scale n := mul_le_mul_of_nonneg_right hbig hs0
      _ = _ := by unfold scale; rw [← Real.rpow_add hx]; congr 1; ring
  refine ⟨he, Nat.floor_mono hmul, ?_⟩
  intro p hp
  have hp' : t*scale n < p := Nat.lt_of_floor_lt hp
  have hsp : scale n < p := lt_of_le_of_lt (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) hs0]) hp'
  have heq : (scale n)^3 = (n:ℝ) := by
    unfold scale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hlt := pow_lt_pow_left₀ hsp hs0 (by decide : 3 ≠ 0)
  rw [heq] at hlt
  exact_mod_cast hlt

theorem parity_window_from_box_rates (t δ η κ C D : ℝ) (ht : 1 < t)
    (hd : 0 ≤ δ) (hd' : δ < 1/6) (hs : 2*δ < η) (hκ : 0 < κ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hone : ∀ᶠ n : ℕ in atTop, ∀ k, sliceStart n δ ≤ k → k ≤ sliceEnd n →
      |boxExcess (firstHalf n) k| ≤ C*(n:ℝ)^(-η)*(k:ℝ))
    (htwo : ∀ᶠ n : ℕ in atTop, ∀ k, baseCut n t ≤ k → k ≤ sliceStart n δ →
      twoBoxBounds n k (D*(n:ℝ)^(-κ)*(k:ℝ))) :
    Tendsto (fun n => parityWindow n (baseCut n t) (sliceEnd n)) atTop (𝓝 0) := by
  have hu := upper_slice_parity_zero δ η C hd hd' hs hC hone
  have hl : Tendsto (fun n => parityWindow n (baseCut n t) (sliceStart n δ)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    apply eventually_atTop.mp
    filter_upwards [base_geometry t δ ht hd', slice_geometry δ hd hd', htwo,
      (tendsto_order.mp (log_power_error_zero κ (4*D) hκ)).2 ε hε] with n h1 h2 h3 h4
    rw [Real.dist_eq, sub_zero]
    have ha := weighted_two_boxes n _ _ _ (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg n) (-κ)))
      h1.1 h1.2.1 (h2.2.1.trans h2.2.2.1) h1.2.2 h3
    exact ha.trans_lt (by simpa only [mul_assoc] using h4)
  have hsum := hl.add hu
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [base_geometry t δ ht hd', slice_geometry δ hd hd'] with n h1 h2
  exact (parityWindow_join _ _ _ _ h1.2.1 h2.2.1).symm

#print axioms weighted_two_boxes
#print axioms base_geometry
#print axioms parity_window_from_box_rates
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

-- Use a strict exponent margin to absorb the loss of one at the integer endpoint.
theorem power_le_floor_power (a d : ℝ) (ha : 0 ≤ a) (had : a < d) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^a ≤ (⌊(n:ℝ)^d⌋₊:ℝ) := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr had)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [h.eventually (eventually_ge_atTop (2:ℝ)), eventually_ge_atTop (1:ℕ)]
    with n h2 hn
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hx
  have h1 := Real.one_le_rpow hx ha
  have he : (n:ℝ)^a*(n:ℝ)^(d-a) = (n:ℝ)^d := by rw [← Real.rpow_add hx0]; ring_nf
  change 2 ≤ (n:ℝ)^(d-a) at h2
  have hh := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le a)
  linarith [Nat.lt_floor_add_one ((n:ℝ)^d)]

theorem sander_cutoff_domains (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1/10) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(2/5:ℝ) ≤ (sliceStart n δ:ℝ) ∧
      (sliceStart n δ:ℝ)^2 ≤ (n:ℝ)/2 ∧
      (sliceEnd n:ℝ) ≤ (n:ℝ)^(9/10:ℝ)/2 ∧
      (sliceEnd n:ℝ) ≤ (n:ℝ)/2 := by
  have hh := (tendsto_rpow_atTop (show 0 < 2*δ by linarith)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [power_le_floor_power (2/5) (1/2-δ) (by norm_num) (by linarith),
    hh.eventually (eventually_ge_atTop (2:ℝ)), eventually_ge_atTop (1:ℕ)] with n hl h2 hn
  change 2 ≤ (n:ℝ)^(2*δ) at h2
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hx
  have hu := Nat.floor_le (Real.rpow_nonneg hx0.le (1/2-δ))
  have hpow : ((n:ℝ)^(1/2-δ))^2 * (n:ℝ)^(2*δ) = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    norm_num
    ring_nf
    simp
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hh' := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((n:ℝ)^(1/2-δ)))
  have hk : (n:ℝ)^(1/10:ℝ) ≤ (paperK n:ℝ) := Nat.le_ceil _
  have hkp : 0 < (paperK n:ℝ) := (Real.rpow_pos_of_pos hx0 _).trans_le hk
  have hy := Nat.floor_le (show 0 ≤ yCut n (paperK n) by unfold yCut; positivity)
  have h9 : (n:ℝ)^(9/10:ℝ)*(n:ℝ)^(1/10:ℝ) = n := by rw [← Real.rpow_add hx0]; norm_num
  have hr : (sliceEnd n:ℝ) ≤ (n:ℝ)^(9/10:ℝ)/2 := by
    apply hy.trans
    apply (div_le_iff₀ (by positivity : 0 < 2*(paperK n:ℝ))).mpr
    have hh'' := mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hx0.le (9/10:ℝ))
    linarith only [h9, hh'']
  have hl' : (n:ℝ)^(9/10:ℝ) ≤ n := by
    calc
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := Real.rpow_one _
  exact ⟨hl, by change (⌊(n:ℝ)^(1/2-δ)⌋₊:ℝ)^2 ≤ _; linarith only [hpow, hs, hh'],
    hr, hr.trans (by linarith only [hl'])⟩

#print axioms sander_cutoff_domains
end AsalSecim


namespace AsalSecim

/-- The density exponent in Sander's first error, after division by P. -/
theorem sander_density_saving {n x P a c : ℝ}
    (hn : 1 < n) (hx : 1 < x) (hxn : x ≤ n) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hP : n ^ a ≤ P) :
    P ^ (-c * (Real.log P / Real.log x)^2) ≤ n ^ (-c * a^3) := by
  have hn0 : 0 < n := by linarith
  have hp₁ : 1 ≤ P := (Real.one_le_rpow hn.le ha).trans hP
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hn0 a) hP
  rw [Real.log_rpow hn0] at hl
  have hratio : a ≤ Real.log P / Real.log x := by
    apply (le_div_iff₀ (Real.log_pos hx)).mpr
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hxn) ha).trans hl
  have hsq : a^2 ≤ (Real.log P / Real.log x)^2 := by
    exact pow_le_pow_left₀ ha hratio 2
  calc
    _ ≤ P ^ (-c * a^2) := Real.rpow_le_rpow_of_exponent_le hp₁
      (mul_le_mul_of_nonpos_left hsq (by linarith))
    _ ≤ (n^a) ^ (-c * a^2) := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hn0 _) hP (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))
    _ = _ := by rw [← Real.rpow_mul hn0.le]; congr 1; ring

/-- The second relative error with x = n/2. -/
theorem sander_second_saving {n P u v : ℝ} (hn : 0 < n)
    (hP : 0 ≤ P) (hub : P ≤ n^u) (hv : 0 ≤ v) :
    P^v / Real.sqrt (n/2) ≤ Real.sqrt 2 * n^(u*v-1/2) := by
  have h := Real.rpow_le_rpow hP hub hv
  rw [← Real.rpow_mul hn.le] at h
  rw [Real.sqrt_div hn.le, Real.rpow_sub hn, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ n^(u*v) / (Real.sqrt n / Real.sqrt 2) := by gcongr
    _ = _ := by ring_nf; field_simp


/-- Both relative errors times the logarithmic loss, uniformly in the cutoff P. -/
theorem sander_relative_budget {n x P a c u v s : ℝ} {d : ℕ}
    (hn : 1 < n) (hx : 1 < x) (hxval : x = n/2)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hl : n^a ≤ P) (hu : P ≤ n^u)
    (hfirst : 2*s ≤ c*a^3) (hsecond : 2*s ≤ 1/2-u*v)
    (hlog : (Real.log n)^d * n^(-(2*s)) ≤ n^(-s)) :
    (P^(-c*(Real.log P / Real.log x)^2) + P^v / Real.sqrt x) * (Real.log x)^d
      ≤ (1+Real.sqrt 2)*n^(-s) := by
  have hxn : x ≤ n := by linarith
  have hp : 0 ≤ P := (Real.rpow_nonneg (by linarith : 0 ≤ n) _).trans hl
  have h1 := (sander_density_saving hn hx hxn ha hc hl).trans
    (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith : -c*a^3 ≤ -(2*s)))
  have h2 : P^v / Real.sqrt x ≤ Real.sqrt 2 * n^(-(2*s)) := by
    rw [hxval]
    exact (sander_second_saving (by linarith) hp hu hv).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))
        (Real.sqrt_nonneg _))
  have h3 := pow_le_pow_left₀ (Real.log_nonneg hx.le) (Real.log_le_log (by linarith) hxn) d
  calc
    _ ≤ (n^(-(2*s)) + Real.sqrt 2*n^(-(2*s))) * (Real.log n)^d :=
      mul_le_mul (add_le_add h1 h2) h3 (pow_nonneg (Real.log_nonneg hx.le) _) (by positivity)
    _ = (1+Real.sqrt 2)*((Real.log n)^d*n^(-(2*s))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Restore the factor P appearing in the published absolute counting error. -/
theorem sander_absolute_budget {P x z v L B : ℝ} (hp : 0 < P)
    (h : (P^z + P^v / Real.sqrt x)*L ≤ B) :
    (P^((1:ℝ)+z) + P^((1:ℝ)+v) / Real.sqrt x)*L ≤ P*B := by
  rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one]
  calc
    _ = P*((P^z + P^v / Real.sqrt x)*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

#print axioms sander_absolute_budget
#print axioms sander_relative_budget

#print axioms sander_density_saving
#print axioms sander_second_saving
end AsalSecim

namespace AsalSecim.ThetaWindow
open Filter
open scoped BigOperators Topology
theorem abel_on_slice (D w : ℕ → ℝ) (b r : ℕ) :
    (∑ i ∈ Finset.range r, (D (b+i+1) - D (b+i)) * w (b+i+1)) =
      D (b+r)*w (b+r) - D b*w b +
      ∑ i ∈ Finset.range r, D (b+i)*(w (b+i)-w (b+i+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Finset.sum_range_succ, ih, Nat.add_succ]
    ring

theorem abel_linear_envelope (D w : ℕ → ℝ) (b r : ℕ) (E : ℝ)
    (hD : ∀ k, b ≤ k → k ≤ b+r → |D k| ≤ E*(k:ℝ))
    (hw : ∀ k, b ≤ k → k ≤ b+r → 0 ≤ w k)
    (hm : ∀ k, b ≤ k → k < b+r → w (k+1) ≤ w k) :
    |∑ i ∈ Finset.range r, (D (b+i+1)-D (b+i))*w (b+i+1)| ≤
      E * (2*(b:ℝ)*w b + ∑ i ∈ Finset.range r, w (b+i+1)) := by
  let F (k : ℕ) := E*(k:ℝ)
  have aux (k : ℕ) (hl : b ≤ k) (hr : k ≤ b+r) (u : ℝ) (hu : 0 ≤ u) :
      |D k*u| ≤ F k*u := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_right (hD _ hl hr) hu
  have hs : |∑ i ∈ Finset.range r, D (b+i)*(w (b+i)-w (b+i+1))| ≤
      ∑ i ∈ Finset.range r, F (b+i)*(w (b+i)-w (b+i+1)) := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact aux _ (by omega) (by omega) _ (sub_nonneg.mpr (hm _ (by omega) (by omega)))
  have ha := aux (b+r) (by omega) (by omega) _ (hw (b+r) (by omega) (by omega))
  have hb := aux b (by omega) (by omega) _ (hw b (by omega) (by omega))
  have htri (x y : ℝ) : |x-y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  have hbd := (htri (D (b+r)*w (b+r)) (D b*w b)).trans (add_le_add ha hb)
  rw [abel_on_slice]
  apply (abs_add_le ..).trans ((add_le_add hbd hs).trans ?_)
  have hstep (k : ℕ) : F (k+1)-F k = E := by simp [F]; ring
  have heq := abel_on_slice F w b r
  simp only [hstep, ← Finset.mul_sum] at heq
  change _ ≤ E*(2*(b:ℝ)*w b + _)
  have hFb : F b = E*(b:ℝ) := rfl
  rw [hFb] at heq ⊢
  linarith only [heq]

noncomputable def primeLog (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

theorem theta_step (k : ℕ) :
    Chebyshev.theta ((k+1 : ℕ) : ℝ) - Chebyshev.theta (k : ℝ) = primeLog (k+1) := by
  simp only [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_succ, primeLog]
  split <;> simp_all [Finset.sum_insert, Nat.notMem_primesLE]

noncomputable def mass (b r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, primeLog (b+i+1) / (b+i+1 : ℕ)

theorem reciprocal_slice (b r : ℕ) :
    (∑ i ∈ Finset.range r, ((b+i+1 : ℕ) : ℝ)⁻¹) =
      (harmonic (b+r) : ℝ) - (harmonic b : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show b + r.succ = (b+r)+1 by omega, harmonic_succ]
    push_cast
    ring

theorem prime_mass_error (b r : ℕ) (hb : 0 < b) (E : ℝ)
    (h : ∀ k, b ≤ k → k ≤ b+r → |Chebyshev.theta k - k| ≤ E*k) :
    |mass b r - ((harmonic (b+r) : ℝ) - (harmonic b : ℝ))| ≤
      E*(2 + ((harmonic (b+r) : ℝ) - (harmonic b : ℝ))) := by
  let D (k : ℕ) := Chebyshev.theta k - k
  let w (k : ℕ) := (k : ℝ)⁻¹
  have hstep (k : ℕ) : D (k+1) - D k = primeLog (k+1) - 1 := by
    have hh := theta_step k
    dsimp [D]
    push_cast at hh ⊢
    linarith
  have ha := abel_linear_envelope D w b r E h (fun k _ _ => by dsimp [w]; positivity)
    (fun k hk _ => inv_anti₀ (by exact_mod_cast (hb.trans_le hk)) (by exact_mod_cast Nat.le_succ k))
  simp only [hstep, sub_mul, one_mul, Finset.sum_sub_distrib] at ha
  dsimp [w] at ha
  rw [reciprocal_slice] at ha
  have hc : 2*(b:ℝ)*(b:ℝ)⁻¹ = 2 := by field_simp
  simpa only [hc, mass, div_eq_mul_inv] using ha

theorem mass_log_limit (b r : ℕ → ℕ) (E : ℕ → ℝ)
    (hb : Tendsto b atTop atTop)
    (hN : ∀ᶠ n in atTop, b n+r n ≤ n)
    (hE : ∀ᶠ n in atTop, 0 ≤ E n)
    (hD : ∀ᶠ n in atTop, ∀ k, b n ≤ k → k ≤ b n+r n →
      |Chebyshev.theta k - k| ≤ E n*k)
    (hrate : Tendsto (fun n : ℕ => E n*(3+Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n => mass (b n) (r n) - Real.log (((b n+r n:ℕ):ℝ)/b n)) atTop (𝓝 0) := by
  let R n := b n + r n
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hb
  have hbpos := hb.eventually (eventually_ge_atTop 1)
  have herr : Tendsto (fun n => mass (b n) (r n) -
      ((harmonic (R n):ℝ)-(harmonic (b n):ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hrate
    filter_upwards [hbpos,hN,hE,hD] with n hp hN he hd
    have hm := prime_mass_error (b n) (r n) hp (E n) hd
    rw [Real.norm_eq_abs]
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ he
    have hbn : 0 ≤ (harmonic (b n):ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      positivity
    have hx : Real.log (R n) ≤ Real.log n := Real.log_le_log
      (by exact_mod_cast (show 0 < R n by dsimp [R]; omega)) (by exact_mod_cast hN)
    change 2 + ((harmonic (R n):ℝ) - (harmonic (b n):ℝ)) ≤ _
    linarith [harmonic_le_one_add_log (R n)]
  have hg := (Real.tendsto_harmonic_sub_log.comp hR).sub
    (Real.tendsto_harmonic_sub_log.comp hb)
  have hs := herr.add hg
  simp only [sub_self, add_zero] at hs
  apply hs.congr'
  filter_upwards [hbpos] with n hn
  have hrp : 0 < R n := by dsimp [R]; omega
  rw [Real.log_div (by exact_mod_cast hrp.ne') (by exact_mod_cast (show b n ≠ 0 by omega))]
  dsimp [Function.comp_def, R]
  ring

/-- A global theta estimate suffices for the uncentered prime sum on a polynomial window. -/
theorem mass_log_from_theta (b r : ℕ → ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : Tendsto b atTop atTop) (hN : ∀ᶠ n in atTop, b n+r n ≤ n)
    (hbase : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/4:ℝ) ≤ b n)
    (hθ : ∀ᶠ k : ℕ in atTop, |Chebyshev.theta k - k| ≤ C*k/(Real.log k)^3) :
    Tendsto (fun n => mass (b n) (r n) - Real.log (((b n+r n:ℕ):ℝ)/b n)) atTop (𝓝 0) := by
  let E (n : ℕ) := 64*C/(Real.log n)^3
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos := hL.eventually (eventually_gt_atTop (0:ℝ))
  apply mass_log_limit b r E hb hN
  · filter_upwards [hpos] with n hn
    dsimp [E]; positivity
  · obtain ⟨K,hK⟩ := eventually_atTop.mp hθ
    filter_upwards [hb.eventually (eventually_ge_atTop K), hbase, hpos,
      eventually_ge_atTop (1:ℕ)] with n hk hbase hn hn1
    intro k hl _
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
    have hpow := hbase.trans (show (b n:ℝ) ≤ k by exact_mod_cast hl)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hpow
    rw [Real.log_rpow hn0] at hlog
    have hlogk : 0 < Real.log k := by linarith
    have h3 : (Real.log n)^3 ≤ 64*(Real.log k)^3 := by
      have hle : Real.log n ≤ 4*Real.log k := by linarith
      nlinarith only [pow_le_pow_left₀ hn.le hle 3]
    apply (hK k (hk.trans hl)).trans
    dsimp [E]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hlogk 3) (pow_pos hn 3)]
    calc
      _ ≤ (C*k)*(64*(Real.log k)^3) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · have hi : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL
    have hz : Tendsto (fun n : ℕ => (64*C)*(3*((Real.log n)⁻¹)^3+((Real.log n)⁻¹)^2))
        atTop (𝓝 0) := by
      simpa using ((((hi.pow 3).const_mul 3).add (hi.pow 2)).const_mul (64*C))
    apply hz.congr'
    filter_upwards [hpos] with n hn
    dsimp [E]
    field_simp [hn.ne']

theorem mass_real_window (T Y : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hT : Tendsto T atTop atTop) (hY : Tendsto Y atTop atTop)
    (hord : ∀ᶠ n in atTop, T n ≤ Y n) (hN : ∀ᶠ n in atTop, ⌊Y n⌋₊ ≤ n)
    (hbase : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/4:ℝ) ≤ ⌊T n⌋₊)
    (hθ : ∀ᶠ k : ℕ in atTop, |Chebyshev.theta k - k| ≤ C*k/(Real.log k)^3) :
    Tendsto (fun n => mass ⌊T n⌋₊ (⌊Y n⌋₊-⌊T n⌋₊) - Real.log (Y n/T n)) atTop (𝓝 0) := by
  have heq : ∀ᶠ n in atTop, ⌊T n⌋₊+(⌊Y n⌋₊-⌊T n⌋₊) = ⌊Y n⌋₊ := by
    filter_upwards [hord] with n hn
    have := Nat.floor_mono hn
    omega
  have hm := mass_log_from_theta (fun n => ⌊T n⌋₊) (fun n => ⌊Y n⌋₊-⌊T n⌋₊) C hC
    (tendsto_nat_floor_atTop.comp hT) (by filter_upwards [hN,heq] with n hn he; simpa [he] using hn)
    hbase hθ
  have hlog (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
      Tendsto (fun n => Real.log ((⌊f n⌋₊:ℝ)/f n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp
        ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hf)
  have hall := hm.add ((hlog Y hY).sub (hlog T hT))
  simp only [sub_zero, add_zero] at hall
  apply hall.congr'
  filter_upwards [heq, hT.eventually (eventually_ge_atTop 1),
    hY.eventually (eventually_ge_atTop 1)] with n he ht hy
  have hft : (⌊T n⌋₊:ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.mpr ht).ne'
  have hfy : (⌊Y n⌋₊:ℝ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.mpr hy).ne'
  simp only [he, Real.log_div hfy hft, Real.log_div hft (by linarith : T n ≠ 0),
    Real.log_div hfy (by linarith : Y n ≠ 0), Real.log_div (by linarith : Y n ≠ 0)
    (by linarith : T n ≠ 0)]
  ring

#print axioms prime_mass_error
#print axioms mass_log_limit
#print axioms mass_log_from_theta
#print axioms mass_real_window
end AsalSecim.ThetaWindow
namespace AsalSecim
open Filter
open scoped Topology

/-- Absolute error expression in Sander's counting theorem, before its implied constant. -/
noncomputable def countingError (n P c v : ℝ) (d : ℕ) : ℝ :=
  (P^(1-c*(Real.log P / Real.log (n/2))^2) +
   P^(1+v) / Real.sqrt (n/2)) * (Real.log (n/2))^d

theorem countingError_uniform (a c u v s : ℝ) (d : ℕ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : 0 ≤ v) (hs : 0 < s)
    (hfirst : 2*s ≤ c*a^3) (hsecond : 2*s ≤ 1/2-u*v) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℝ, (n:ℝ)^a ≤ P → P ≤ (n:ℝ)^u →
      countingError n P c v d ≤ P*((1+Real.sqrt 2)*(n:ℝ)^(-s)) := by
  have hlim : Tendsto (fun n : ℕ => (Real.log n)^d / (n:ℝ)^s) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop (d:ℝ) hs).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (3:ℕ)] with n hlog hn P hlo hhi
  have hx : (2:ℝ) < n := by exact_mod_cast (show 2<n by omega)
  have hp := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith : 0<(n:ℝ)) a) hlo
  have hlogs : (Real.log n)^d * (n:ℝ)^(-(2*s)) ≤ (n:ℝ)^(-s) := by
    have he : (n:ℝ)^(-(2*s)) = ((n:ℝ)^s)⁻¹*(n:ℝ)^(-s) := by
      rw [← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_add (by linarith : 0<(n:ℝ))]
      congr 1
      ring
    rw [he, ← mul_assoc, ← div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right hlog.le (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))
  unfold countingError
  simpa only [sub_eq_add_neg, neg_mul] using
    sander_absolute_budget hp (sander_relative_budget (by linarith : 1<(n:ℝ))
      (by linarith : 1<(n:ℝ)/2) rfl ha hc hv hlo hhi hfirst hsecond hlogs)

noncomputable def countEta (c : ℝ) := min (8*c/125) (41/1000) / 2
noncomputable def countDelta (η : ℝ) := min (1/40) (η/8)
noncomputable def countKappa (c δ : ℝ) := min (c/64) (δ/2+δ^2) / 2

/-- From the two absolute counting estimates, including their logarithmic losses,
to cancellation of the factorial valuation parity on the entire lower window. -/
theorem parity_from_source_errors (t c₁ c₂ M N : ℝ) (ht : 1<t)
    (hc₁ : 0<c₁) (hc₂ : 0<c₂) (hM : 0≤M) (hN : 0≤N)
    (one : ∀ᶠ n : ℕ in atTop, ∀ k, sliceStart n (countDelta (countEta c₁)) ≤ k →
      k ≤ sliceEnd n → |boxExcess (firstHalf n) k| ≤ M*countingError n k c₁ (51/100) 4)
    (two : ∀ᶠ n : ℕ in atTop, ∀ k, baseCut n t ≤ k →
      k ≤ sliceStart n (countDelta (countEta c₁)) →
      twoBoxBounds n k (N*countingError n k c₂ (1+countDelta (countEta c₁)) 8)) :
    Tendsto (fun n => parityWindow n (baseCut n t) (sliceEnd n)) atTop (𝓝 0) := by
  let η := countEta c₁
  let δ := countDelta η
  let κ := countKappa c₂ δ
  have he : 0 < η := by dsimp [η,countEta]; positivity
  have hd : 0 < δ := by dsimp [δ,countDelta]; positivity
  have hd1 : δ ≤ 1/40 := min_le_left _ _
  have hd2 : δ ≤ η/8 := min_le_right _ _
  have hk : 0 < κ := by dsimp [κ,countKappa]; positivity
  have h1 := countingError_uniform (2/5) c₁ (9/10) (51/100) η 4
    (by norm_num) hc₁.le (by norm_num) he
    (by dsimp [η,countEta]; linarith [min_le_left (8*c₁/125) (41/1000)])
    (by dsimp [η,countEta]; linarith [min_le_right (8*c₁/125) (41/1000)])
  have h2 := countingError_uniform (1/4) c₂ (1/2-δ) (1+δ) κ 8
    (by norm_num) hc₂.le (by linarith) hk
    (by dsimp [κ,countKappa]; linarith [min_le_left (c₂/64) (δ/2+δ^2)])
    (by dsimp [κ,countKappa]; nlinarith [min_le_right (c₂/64) (δ/2+δ^2)])
  refine parity_window_from_box_rates t δ η κ (M*(1+Real.sqrt 2)) (N*(1+Real.sqrt 2))
    ht hd.le (by linarith) (by linarith) hk (by positivity) (by positivity) ?_ ?_
  · filter_upwards [one,h1,sander_cutoff_domains δ hd (by linarith)] with n ho h geom k hl hu
    have lo : (n:ℝ)^(2/5:ℝ) ≤ k := geom.1.trans (by exact_mod_cast hl)
    have hi : (k:ℝ) ≤ (n:ℝ)^(9/10:ℝ) := by
      have aux : (k:ℝ) ≤ sliceEnd n := by exact_mod_cast hu
      linarith [geom.2.2.1, Real.rpow_nonneg (Nat.cast_nonneg n) (9/10:ℝ)]
    exact (ho k hl hu).trans ((mul_le_mul_of_nonneg_left (h _ lo hi) hM).trans_eq (by ring))
  · filter_upwards [two,h2,power_le_floor_power (1/4) (1/3) (by norm_num) (by norm_num)]
      with n ho h geom k hl hu
    have floorle : ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ≤ baseCut n t := by
      apply Nat.floor_mono
      change scale n ≤ t * scale n
      exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) ht.le
    have lo : (n:ℝ)^(1/4:ℝ) ≤ k := geom.trans (by exact_mod_cast floorle.trans hl)
    have hi : (k:ℝ) ≤ (n:ℝ)^(1/2-δ) :=
      (show (k:ℝ) ≤ sliceStart n δ by exact_mod_cast hu).trans
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have bnd := (mul_le_mul_of_nonneg_left (h _ lo hi) hN).trans_eq
      (show _ = N*(1+Real.sqrt 2)*(n:ℝ)^(-κ)*(k:ℝ) by ring)
    obtain ⟨hb,hc,hd'⟩ := ho k hl hu
    exact ⟨hb.trans bnd,hc.trans bnd,hd'.trans bnd⟩

theorem stop_and_prime_from_windows (hi : HighPrimeEstimate paperK) (lo : LowPrimeEstimate paperK) :
    StopLimit ∧ ExistsEventually :=
  ⟨stop_from_both_ranges hi lo, exists_from_stop_limit (stop_from_both_ranges hi lo)⟩

#print axioms countingError_uniform
#print axioms parity_from_source_errors
#print axioms stop_and_prime_from_windows
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

noncomputable def blockStart (n j : ℕ) : ℝ := (n:ℝ) / ((2*j+1 : ℕ)+1 : ℕ)

theorem block_right_endpoint (n j : ℕ) :
    blockStart n j + blockLength n j = (n:ℝ) / (2*j+1 : ℕ) := by
  unfold blockStart blockLength
  push_cast
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  field_simp
  ring

/-- A short-interval psi bound and an explicit endpoint budget imply the
upper-window estimate. The analytic inputs are visible hypotheses. -/
theorem upper_from_psi_budget (C : ℝ) (E : ℕ → ℕ → ℝ)
    (input : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (paperK n),
      let x := blockStart n j
      let h := blockLength n j
      1 ≤ x ∧ |Chebyshev.psi (x+h) - Chebyshev.psi x - h| ≤ E n j ∧
        E n j + 2*Real.sqrt (x+h)*Real.log (x+h) + 2*Real.sqrt x*Real.log x ≤
          (C * (Real.log (paperK n : ℝ))⁻¹^2)*h) : HighPrimeEstimate paperK := by
  apply upper_from_mass_alone C
  filter_upwards [input] with n hall j hj
  obtain ⟨hx,hpsi,hbound⟩ := hall j hj
  have hh : 0 ≤ blockLength n j := by unfold blockLength; positivity
  have ht := (theta_interval_from_psi hx hh hpsi).trans hbound
  change |blockPrimeLog n (2*j+1) - blockLength n j| ≤ (C * (Real.log (paperK n : ℝ))⁻¹^2)*blockLength n j
  rw [blockPrimeLog_eq_theta n (2*j+1) (by omega)]
  rw [block_right_endpoint] at ht
  simpa [blockStart, Nat.cast_add, Nat.cast_one] using ht

#print axioms upper_from_psi_budget
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

/-- The accumulated error for the corrected choice in sections 2 and 6. -/
theorem corrected_budget_zero (c M : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => (1+(n:ℝ)^(2*countDelta (countEta c)))*
      (M*(n:ℝ)^(-countEta c)*Real.log n*(3+Real.log n))) atTop (𝓝 0) := by
  have he : 0 < countEta c := by unfold countEta; positivity
  have hd : 0 < countDelta (countEta c) := by unfold countDelta; positivity
  apply quotient_budget_zero _ _ _ hd.le
  linarith [show countDelta (countEta c) ≤ countEta c/8 from min_le_right _ _]

#print axioms corrected_budget_zero
end AsalSecim

namespace AsalSecim
open Filter

/-- At the last cutoff every exponent retained by the rule is at most one. -/
theorem terminal_le_primorial (n : ℕ) : prefixA n n ≤ primorial n := by
  unfold prefixA primorial
  apply Finset.prod_le_prod
  intro p hp
  have h := Finset.mem_filter.mp hp
  have hpn : p ≤ n := by simpa using Finset.mem_range.mp h.1
  by_cases he : exponent n p % 2 = 0
  · simpa [he] using h.2.one_le
  · simp [he,hpn]

theorem factorial_dominates (n : ℕ) (hn : 171 ≤ n) : 64^n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm (n+1)]
    exact Nat.mul_le_mul ih (by omega)

set_option maxHeartbeats 0 in
theorem primorial_midrange : ∀ i : Fin 146,
    primorial (25+i.val)^3 ≤ (25+i.val).factorial := by decide +kernel

theorem terminal_passes_from_25 (n : ℕ) (hn : 25 ≤ n) : (prefixA n n)^3 ≤ n.factorial := by
  apply (Nat.pow_le_pow_left (terminal_le_primorial n) 3).trans
  by_cases h : 171 ≤ n
  · calc
      _ ≤ (4^n)^3 := Nat.pow_le_pow_left (primorial_le_four_pow n) 3
      _ = 64^n := by rw [← pow_mul, Nat.mul_comm n, pow_mul]; norm_num
      _ ≤ _ := factorial_dominates n h
  · simpa [Nat.add_sub_of_le hn] using primorial_midrange ⟨n-25, by omega⟩

/-- Exact existence criterion, including an initially successful cutoff. -/
theorem stop_some_iff_terminal (n : ℕ) :
    (∃ p, stop n = some p) ↔ (prefixA n n)^3 ≤ n.factorial := by
  constructor
  · rintro ⟨p,h⟩
    change (List.range (n+1)).find? _ = some p at h
    have hpn : p ≤ n := by simpa using List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hpass : (prefixA n p)^3 ≤ n.factorial := by simpa using List.find?_some h
    exact (Nat.pow_le_pow_left (prefix_anti n hpn) 3).trans hpass
  · intro h
    obtain ⟨p,_,hp⟩ := stop_before h
    exact ⟨p,hp⟩

set_option maxHeartbeats 0 in
theorem terminal_small : ∀ i : Fin 25,
    ((prefixA i.val i.val)^3 ≤ i.val.factorial ↔ i.val ∉ ([2,3,4,5,7,8,13] : List ℕ)) := by
  decide +kernel

theorem stop_exists_classification (n : ℕ) :
    (∃ p, stop n = some p) ↔ n ∉ ([2,3,4,5,7,8,13] : List ℕ) := by
  rw [stop_some_iff_terminal]
  by_cases hn : n < 25
  · exact terminal_small ⟨n,hn⟩
  · constructor
    · intro _
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · intro _
      exact terminal_passes_from_25 n (by omega)

theorem positive_stop_is_candidate {n p : ℕ} (hp : 0 < p) (he : stop n = some p) :
    p ∈ candidates n := by
  by_contra h
  have hpass : (prefixA n p)^3 ≤ n.factorial := by
    change (List.range (n+1)).find? _ = some p at he
    simpa using List.find?_some he
  obtain ⟨q,hq,hfound⟩ := stop_before (show (prefixA n (p-1))^3 ≤ n.factorial by
    rw [unchanged_before hp h]; exact hpass)
  have heq := Option.some.inj (hfound.symm.trans he)
  omega

#print axioms stop_exists_classification
#print axioms positive_stop_is_candidate
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

/-- Uniform geometry in the start coordinate of each odd-quotient block. -/
theorem block_geometry_quarter :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (paperK n),
      (paperK n : ℝ) ≤ blockStart n j ∧ 1 ≤ blockStart n j ∧
      (blockStart n j)^(3/4:ℝ) ≤ blockLength n j ∧ blockLength n j ≤ blockStart n j := by
  have limit := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [limit.eventually (eventually_ge_atTop (4:ℝ))] with n hlarge j hj
  let v := (n:ℝ)^(1/10:ℝ)
  change 4 ≤ v at hlarge
  have hv : 0 < v := by linarith
  have hpow : v^10 = (n:ℝ) := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hk : (paperK n : ℝ) ≤ 2*v := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) (1/10:ℝ))
    change (⌈v⌉₊ : ℝ) ≤ 2*v
    change (⌈v⌉₊ : ℝ) < v+1 at this
    linarith
  let m := 2*(j:ℝ)+1
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hmk : m+1 ≤ 2*(paperK n : ℝ) := by
    have h : (j:ℝ)+1 ≤ paperK n := by exact_mod_cast Finset.mem_range.mp hj
    dsimp [m]; linarith
  have hnpos : 0 < (n:ℝ) := by rw [← hpow]; positivity
  let x := blockStart n j
  have hx : x = (n:ℝ)/(m+1) := by simp [x,blockStart,m]
  have hxpos : 0 < x := by rw [hx]; positivity
  have hden : (m+1)^5 ≤ (n:ℝ) := by
    calc
      _ ≤ (v^2)^5 := by apply pow_le_pow_left₀ (by linarith) _ 5; nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hlarge)]
      _ = _ := by rw [← hpow]; ring
  have hx4 : (m+1)^4 ≤ x := by rw [hx,le_div_iff₀ (by linarith)]; nlinarith only [hden]
  have hx1 : 1 ≤ x := (one_le_pow₀ (n := 4) (show 1 ≤ m+1 by linarith)).trans hx4
  have hkx : (paperK n : ℝ) ≤ x := by
    rw [hx,le_div_iff₀ (by linarith)]
    calc
      _ ≤ v^2*v^2 := by apply mul_le_mul (by nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hlarge)]) (by nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hlarge)]) (by linarith) (sq_nonneg _)
      _ ≤ v^10 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := hpow
  have hm4 : m ≤ x^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ (m+1)^4 by positivity) hx4 (by norm_num : (0:ℝ)≤1/4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ m+1)] at h
    norm_num at h
    linarith
  have hlen : blockLength n j = x/m := by
    rw [hx,div_div]; unfold blockLength; dsimp [m]; congr 1; ring
  refine ⟨hkx,hx1,?_,?_⟩
  · rw [hlen,le_div_iff₀ (show 0 < m by linarith)]
    calc
      _ ≤ x^(3/4:ℝ)*x^(1/4:ℝ) := mul_le_mul_of_nonneg_left hm4 (Real.rpow_nonneg hxpos.le _)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  · rw [hlen]; exact div_le_self hxpos.le hm

/-- All fixed logarithmic factors in the length condition of Theorem 28.5
are absorbed uniformly, including the factor from G(x) = log(x)^3. -/
theorem mv_length_for_all_blocks (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (paperK n),
      let x := blockStart n j
      x^(7/12:ℝ) * (Real.log x)^B ≤ blockLength n j := by
  have small := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero
  obtain ⟨X,hX⟩ := eventually_atTop.mp (small.eventually_lt_const (by norm_num : (0:ℝ)<1))
  filter_upwards [block_geometry_quarter, (tendsto_natCast_atTop_atTop.comp paperK_tendsto).eventually
      (eventually_ge_atTop X)] with n geom hn j hj
  obtain ⟨hk,hx,hpow,_⟩ := geom j hj
  let x := blockStart n j
  have hx0 : 0 < x := by dsimp [x]; linarith
  have h := hX x (le_trans hn hk)
  change (Real.log x)^B/x^(1/6:ℝ) < 1 at h
  have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 (1/6:ℝ))).mp h
  calc
    _ ≤ x^(7/12:ℝ)*x^(1/6:ℝ) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le _)
    _ = x^(3/4:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    _ ≤ _ := hpow

#print axioms block_geometry_quarter
#print axioms mv_length_for_all_blocks
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

/-- Specialization of the uniform short-interval prime number theorem needed
here, using psi with its prime powers still included. -/
def PsiThreeQuarter (D : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, x^(3/4:ℝ) ≤ h → h ≤ x →
    |Chebyshev.psi (x+h) - Chebyshev.psi x - h| ≤ D*(Real.log x)⁻¹^2*h

theorem upper_from_three_quarter (D : ℝ) (hD : 0 ≤ D) (source : PsiThreeQuarter D) :
    HighPrimeEstimate paperK := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp source
  have lim := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (lim.eventually_lt_const (by norm_num : (0:ℝ)<1))
  have hk := (tendsto_natCast_atTop_atTop (R := ℝ)).comp paperK_tendsto
  apply upper_from_psi_budget (D+12) (fun n j => D*(Real.log (blockStart n j))⁻¹^2 * blockLength n j)
  filter_upwards [block_geometry_quarter,hk.eventually (eventually_ge_atTop (max 2 (max X Y)))] with n geom hn j hj
  obtain ⟨hkx,hx1,hlo,hhi⟩ := geom j hj
  let x := blockStart n j
  let h := blockLength n j
  have hK : (2:ℝ) ≤ paperK n := le_trans (le_max_left ..) hn
  have hx2 : 2 ≤ x := hK.trans hkx
  have hx : 0 < x := by linarith
  have hh : 0 ≤ h := (Real.rpow_nonneg hx.le _).trans hlo
  have hxy : max X Y ≤ x := ((le_max_right ..).trans hn).trans hkx
  have hs := hX x ((le_max_left ..).trans hxy) h hlo hhi
  have hlog := hY x ((le_max_right ..).trans hxy)
  change (Real.log x)^(3:ℝ)/x^(1/4:ℝ) < 1 at hlog
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hlog
  have h3 : (Real.log x)^3 ≤ x^(1/4:ℝ) := by
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos hx _)).mp hlog
    linarith
  have sqrtlog : Real.sqrt x * Real.log x ≤ (Real.log x)⁻¹^2*h := by
    have hm := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg x)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx] at hm
    norm_num at hm
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hl)]
    calc
      _ = x^(1/2:ℝ)*(Real.log x)^3 := by rw [Real.sqrt_eq_rpow]; ring
      _ ≤ _ := hm.trans hlo
  have hdouble : x+h ≤ 2*x := by change h ≤ x at hhi; linarith
  have hroot : Real.sqrt (x+h) ≤ 2*Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (2*x) := Real.sqrt_le_sqrt hdouble
      _ = Real.sqrt 2*Real.sqrt x := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x)
  have hlog2 : Real.log (x+h) ≤ 2*Real.log x := by
    have h := Real.log_le_log (show 0 < x+h by linarith) hdouble
    rw [Real.log_mul (by norm_num) hx.ne'] at h
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hx2]
  have hcor := mul_le_mul hroot hlog2 (Real.log_nonneg (by linarith)) (by positivity)
  have hKlog : 0 < Real.log (paperK n : ℝ) := Real.log_pos (by linarith)
  have hmono : (Real.log x)⁻¹^2 ≤ (Real.log (paperK n : ℝ))⁻¹^2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (Real.log_nonneg hx1)) (inv_anti₀ hKlog (Real.log_le_log (by linarith) hkx)) 2
  refine ⟨hx1,hs,?_⟩
  change D*(Real.log x)⁻¹^2*h + 2*Real.sqrt (x+h)*Real.log (x+h) + 2*Real.sqrt x*Real.log x ≤ _
  calc
    _ ≤ (D+12)*(Real.log x)⁻¹^2*h := by nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx1)]
    _ ≤ _ := by gcongr

#print axioms upper_from_three_quarter
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

/-- The exponentially decreasing term in (28.31) is eventually at most
the reciprocal cube of log x, for every fixed positive source constant. -/
theorem mv_exp_absorbed (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-((Real.log x / (c*Real.log (Real.log x)))^(1/3:ℝ))) ≤
        ((Real.log x)^3)⁻¹ := by
  have lim := ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  filter_upwards [lim.eventually_lt_const (show (0:ℝ)<(27*c)⁻¹ by positivity),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with x h hx
  let y := Real.log x
  change (Real.log y)^(4:ℝ)/y^(1:ℝ) < (27*c)⁻¹ at h
  rw [Real.rpow_one, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  have hy : 1 < y := hx
  have hl : 0 < Real.log y := Real.log_pos hy
  have hy0 : 0 < y := by linarith
  have h4 : (27*c)*(Real.log y)^4 ≤ y := by
    rw [inv_eq_one_div,div_lt_div_iff₀ hy0 (by positivity)] at h
    linarith
  have h3 : (3*Real.log y)^3 ≤ y/(c*Real.log y) := by
    apply (le_div_iff₀ (mul_pos hc hl)).mpr
    nlinarith only [h4]
  have hs := Real.rpow_le_rpow (show 0 ≤ (3*Real.log y)^3 by positivity) h3 (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ 3*Real.log y by positivity)] at hs
  norm_num at hs
  calc
    _ ≤ Real.exp (-(3*Real.log y)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, show 3*Real.log y = Real.log (y^3) by rw [Real.log_pow]; norm_num, Real.exp_log (show 0<y^3 by positivity)]

/-- Montgomery--Vaughan (28.31) at G(x)=(log x)^3 with its original
exponential remainder and its exact combined logarithmic length exponent. -/
def MVLogCube (c M : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ h : ℝ,
    x^(7/12:ℝ)*(Real.log x)^(c+21/2) ≤ h → h ≤ x →
    |Chebyshev.psi (x+h)-Chebyshev.psi x-h| ≤
      M*(h/((Real.log x)^3) + h*Real.exp (-((Real.log x/(c*Real.log (Real.log x)))^(1/3:ℝ))))

theorem upper_from_mv_log_cube (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (src : MVLogCube c M) : HighPrimeEstimate paperK := by
  apply upper_from_three_quarter (2*M) (by positivity)
  have lim := (isLittleO_log_rpow_rpow_atTop (c+21/2) (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero
  filter_upwards [src,mv_exp_absorbed c hc,lim.eventually_lt_const (by norm_num : (0:ℝ)<1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)), eventually_gt_atTop (1:ℝ)] with x source ex hlog hl hx h hlen hh
  have hx0 : 0<x := by linarith
  have hh0 : 0≤h := (Real.rpow_nonneg hx0.le _).trans hlen
  change (Real.log x)^(c+21/2)/x^(1/6:ℝ) < 1 at hlog
  have len : x^(7/12:ℝ)*(Real.log x)^(c+21/2) ≤ h := by
    calc
      _ ≤ x^(7/12:ℝ)*x^(1/6:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0.le _)
        linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos hx0 (1/6:ℝ))).mp hlog]
      _ = x^(3/4:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ _ := hlen
  have invle : ((Real.log x)^3)⁻¹ ≤ (Real.log x)⁻¹^2 := by
    rw [inv_pow]; exact inv_pow_le_inv_pow_of_le hl (by decide)
  apply (source h len hh).trans
  rw [div_eq_mul_inv]
  calc
    _ ≤ M*(h*((Real.log x)⁻¹^2)+h*((Real.log x)⁻¹^2)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left invle hh0)
        (mul_le_mul_of_nonneg_left (ex.trans invle) hh0)) hM
    _ = _ := by ring

#print axioms mv_exp_absorbed
#print axioms upper_from_mv_log_cube
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology BigOperators

noncomputable def primeTerm (n b p : ℕ) : ℝ :=
  if p.Prime then weight n b p else 0

theorem low_floor_sum (n b : ℕ) (y : ℝ) (hy : 0 ≤ y) (hr : ⌊y⌋₊ ≤ n) :
    low n b y = ∑ p ∈ Finset.range (⌊y⌋₊+1), primeTerm n b p := by
  classical
  unfold low primeSet
  rw [Finset.sum_filter]
  let R := ⌊y⌋₊
  have he : n+1 = R+1+(n-R) := by dsimp [R]; omega
  rw [he, Finset.sum_range_add]
  have htail : (∑ i ∈ Finset.range (n-R),
      (if (R+1+i).Prime then if ((R+1+i : ℕ):ℝ) ≤ y then weight n b (R+1+i) else 0 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h : ¬ ((R+1+i : ℕ):ℝ) ≤ y := by
      rw [← Nat.le_floor_iff hy]
      change ¬ R+1+i ≤ R
      omega
    simp only [if_neg h, ite_self]
  rw [htail, add_zero]
  apply Finset.sum_congr rfl
  intro p hp
  have h : (p:ℝ) ≤ y := (Nat.le_floor_iff hy).mp (by simpa using Finset.mem_range.mp hp)
  simp [primeTerm,h]

theorem small_prime_bound (n b : ℕ) (hb : 1 ≤ b) :
    |∑ p ∈ Finset.range (b+1), primeTerm n b p| ≤ (b+1 : ℕ)*Real.log b := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ Finset.range (b+1), Real.log (b:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpb : p ≤ b := by simpa using Finset.mem_range.mp hp
      have hb' : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hb)
      by_cases hh : p.Prime
      · have hp' : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hh.one_le)
        have hl := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast hh.pos) (show (p:ℝ) ≤ b by exact_mod_cast hpb)
        by_cases he : exponent n p % 2 = 0 <;> simp [primeTerm,weight,usedFactor,hh,hpb,he,abs_of_nonneg hp',hl,hb']
      · simp [primeTerm,hh,hb']
    _ = _ := by simp

theorem primeTerm_decompose (n b p : ℕ) (hbp : b < p) (hc : n < p^3) :
    primeTerm n b p = lowerErrorTerm n p + (n:ℝ) *
      (centeredPrime (fun k => exponent n k % 2 = 1) p * logPrimeWeight p +
       (ThetaWindow.primeLog p / p)/2) := by
  classical
  by_cases hp : p.Prime
  · have he := exponent_odd_boxes hp hc
    by_cases ho : oddBoxes n p
    · have h1 := he.mpr ho
      have h0 : exponent n p % 2 ≠ 0 := by omega
      simp [primeTerm,weight,usedFactor,lowerErrorTerm,centeredPrime,logPrimeWeight,
        ThetaWindow.primeLog,hp,ho,h1,h0,not_le.mpr hbp,Real.log_pow]
      <;> ring_nf <;> simp
    · have h1 := mt he.mp ho
      have h0 : exponent n p % 2 = 0 := by omega
      simp [primeTerm,weight,usedFactor,lowerErrorTerm,centeredPrime,logPrimeWeight,
        ThetaWindow.primeLog,hp,ho,h1,h0]
      <;> ring_nf <;> simp
  · simp [primeTerm,lowerErrorTerm,centeredPrime,ThetaWindow.primeLog,hp]

#print axioms low_floor_sum
#print axioms small_prime_bound
#print axioms primeTerm_decompose
end AsalSecim
namespace AsalSecim
open scoped BigOperators

theorem low_exact_window (n b : ℕ) (y : ℝ) (hy : 0 ≤ y) (hn : ⌊y⌋₊ ≤ n)
    (hb : b ≤ ⌊y⌋₊) (hc : ∀ p, b < p → n < p^3) :
    low n b y = (∑ p ∈ Finset.range (b+1), primeTerm n b p) +
      (∑ i ∈ Finset.range (⌊y⌋₊-b), lowerErrorTerm n (b+i+1)) +
      (n:ℝ)*(parityWindow n b ⌊y⌋₊ + ThetaWindow.mass b (⌊y⌋₊-b)/2) := by
  rw [low_floor_sum n b y hy hn, show ⌊y⌋₊+1 = (b+1)+(⌊y⌋₊-b) by omega, Finset.sum_range_add]
  rw [add_assoc]
  congr 1
  unfold parityWindow ThetaWindow.mass
  rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b+1+i = b+i+1 by omega]
  exact primeTerm_decompose n b _ (by omega) (hc _ (by omega))

#print axioms low_exact_window
end AsalSecim
namespace AsalSecim

theorem low_residual_bound (n b : ℕ) (y : ℝ) (hy : 0 ≤ y) (hr : ⌊y⌋₊ ≤ n)
    (hb : b ≤ ⌊y⌋₊) (hn : 0 < n) (hb' : 0 < b) (hc : ∀ p, b < p → n < p^3) :
    |low n b y / n - (parityWindow n b ⌊y⌋₊ + ThetaWindow.mass b (⌊y⌋₊-b)/2)| ≤
    (b+1 : ℕ)*Real.log b/n + (((⌊y⌋₊-b : ℕ):ℝ)/n + 1/(b:ℝ))*Real.log (⌊y⌋₊:ℝ) := by
  let S := ∑ p ∈ Finset.range (b+1), primeTerm n b p
  let E := ∑ i ∈ Finset.range (⌊y⌋₊-b), lowerErrorTerm n (b+i+1)
  let M := parityWindow n b ⌊y⌋₊ + ThetaWindow.mass b (⌊y⌋₊-b)/2
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have he := lower_normalized_error n b (⌊y⌋₊-b) hn hb' (fun p hp _ _ => hc p hp)
  rw [show b+(⌊y⌋₊-b) = ⌊y⌋₊ by omega] at he
  have hh : low n b y / n - M = S/n+E/n := by
    rw [show low n b y = S+E+(n:ℝ)*M from low_exact_window n b y hy hr hb hc]
    field_simp [hx.ne']
    <;> ring
  rw [show low n b y / n - _ = _ from hh]
  apply (abs_add_le _ _).trans
  apply add_le_add _ he
  rw [abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right (small_prime_bound n b hb') hx.le

#print axioms low_residual_bound
end AsalSecim
namespace AsalSecim
/-- Both finite error budgets share a single negative power. -/
theorem low_budget_majorant {n b R : ℝ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hbr : b ≤ R) (hR : R ≤ n^(9/10:ℝ)) (hlo : n^(1/10:ℝ) ≤ b) :
    (b+1)*Real.log b/n + ((R-b)/n + 1/b)*Real.log R ≤
      4*(Real.log n / n^(1/10:ℝ)) := by
  have hn' : 0 < n := by linarith
  have hp := Real.rpow_pos_of_pos hn' (1/10:ℝ)
  have hid : n^(9/10:ℝ)*n^(1/10:ℝ) = n := by
    rw [← Real.rpow_add hn']; norm_num
  have hrn : R ≤ n := hR.trans (by
    calc n^(9/10:ℝ) ≤ n^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
         _ = _ := Real.rpow_one _)
  have hlog := Real.log_nonneg hn
  have hlb := Real.log_le_log (by linarith : 0 < b) (hbr.trans hrn)
  have hlr := Real.log_le_log (by linarith : 0 < R) hrn
  have hr : R/n ≤ 1/n^(1/10:ℝ) := by
    rw [div_le_div_iff₀ hn' hp, one_mul]
    exact (mul_le_mul_of_nonneg_right hR hp.le).trans_eq hid
  have hs : (b+1)/n ≤ 2*(1/n^(1/10:ℝ)) := by
    calc (b+1)/n ≤ (R+R)/n := div_le_div_of_nonneg_right (by linarith) hn'.le
         _ = 2*(R/n) := by ring
         _ ≤ _ := by linarith
  have he : (R-b)/n + 1/b ≤ 2*(1/n^(1/10:ℝ)) := by
    have hx := div_le_div_of_nonneg_right (show R-b ≤ R by linarith) hn'.le
    have hi := one_div_le_one_div_of_le hp hlo
    linarith
  have h1 := mul_le_mul hs hlb (Real.log_nonneg hb) (by positivity)
  have h2 := mul_le_mul he hlr (Real.log_nonneg (hb.trans hbr)) (by positivity)
  linarith only [show (b+1)*Real.log b/n = ((b+1)/n)*Real.log b by ring,
    show 4*(Real.log n/n^(1/10:ℝ)) = 2*(1/n^(1/10:ℝ))*Real.log n +
      2*(1/n^(1/10:ℝ))*Real.log n by ring, h1,h2]

#print axioms low_budget_majorant
end AsalSecim
namespace AsalSecim
open Filter
open scoped Topology

theorem low_residual_vanishes (t : ℝ) (ht : 1 < t) :
    Tendsto (fun n : ℕ => low n (baseCut n t) (yCut n (paperK n))/n -
      (parityWindow n (baseCut n t) (sliceEnd n) +
      ThetaWindow.mass (baseCut n t) (sliceEnd n-baseCut n t)/2)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => 4*(Real.log n/(n:ℝ)^(1/10:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/10)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul 4)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [(tendsto_order.mp lim).2 ε hε, base_geometry t (1/40) ht (by norm_num),
    slice_geometry (1/40) (by norm_num) (by norm_num), sander_cutoff_domains (1/40) (by norm_num) (by norm_num),
    power_le_floor_power (1/10) (1/3) (by norm_num) (by norm_num), eventually_ge_atTop (1:ℕ)]
    with n he hb hs hg hpow hn
  have hb1 : (1:ℝ) ≤ baseCut n t := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hb.1
  have hr := hb.2.1.trans hs.2.1
  have hfloor : ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ≤ baseCut n t := by
    apply Nat.floor_mono
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) ht.le
  have hlo := hpow.trans (show (⌊(n:ℝ)^(1/3:ℝ)⌋₊:ℝ) ≤ baseCut n t by exact_mod_cast hfloor)
  have h := low_residual_bound n (baseCut n t) (yCut n (paperK n)) (by unfold yCut; positivity)
    hs.2.2.1 hr (by omega) (by exact_mod_cast hb1) hb.2.2
  change _ ≤ ((baseCut n t + 1 : ℕ):ℝ)*_/_ +
    (((sliceEnd n-baseCut n t : ℕ):ℝ)/_ + _)*Real.log (sliceEnd n:ℝ) at h
  rw [Nat.cast_sub hr, Nat.cast_add_one] at h
  rw [Real.dist_eq, sub_zero]
  exact h.trans_lt ((low_budget_majorant (by exact_mod_cast hn) hb1 (by exact_mod_cast hr)
    (by linarith [hg.2.2.1, Real.rpow_nonneg (Nat.cast_nonneg n) (9/10:ℝ)]) hlo).trans_lt he)

theorem low_from_parity_and_mass
    (hp : ∀ t : ℝ, 1 < t → Tendsto (fun n => parityWindow n (baseCut n t) (sliceEnd n)) atTop (𝓝 0))
    (hm : ∀ t : ℝ, 1 < t → Tendsto (fun n => ThetaWindow.mass (baseCut n t) (sliceEnd n-baseCut n t) -
      Real.log (yCut n (paperK n)/(t*scale n))) atTop (𝓝 0)) : LowPrimeEstimate paperK := by
  intro t ht
  have h := ((low_residual_vanishes t ht).add (hp t ht)).add ((hm t ht).div_const 2)
  simp only [add_zero, zero_div] at h
  apply h.congr
  intro n
  change (_ - (_ + _/2) + _) + (_ - _)/2 = _
  unfold baseCut
  ring

#print axioms low_residual_vanishes
#print axioms low_from_parity_and_mass
end AsalSecim
namespace AsalSecim
open Filter
open scoped Topology

theorem low_from_parity_and_theta (C : ℝ) (hC : 0 ≤ C)
    (hθ : ∀ᶠ k : ℕ in atTop, |Chebyshev.theta k - k| ≤ C*k/(Real.log k)^3)
    (hp : ∀ t : ℝ, 1 < t → Tendsto (fun n => parityWindow n (baseCut n t) (sliceEnd n)) atTop (𝓝 0)) :
    LowPrimeEstimate paperK := by
  apply low_from_parity_and_mass hp
  intro t ht
  have hT : Tendsto (fun n => t*scale n) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
       (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul_atTop (by linarith)
  have hord : ∀ᶠ n : ℕ in atTop, t*scale n ≤ yCut n (paperK n) := by
    filter_upwards [hT.eventually (eventually_ge_atTop (1:ℝ)), paperK_geometry (2*t) (by linarith)] with n hn hg
    have hf := Nat.lt_floor_add_one ((2*t)*scale n)
    linarith only [hn,hf,hg.2.1]
  apply ThetaWindow.mass_real_window _ _ C hC hT (tendsto_atTop_mono' atTop hord hT) hord
  · filter_upwards [slice_geometry 0 (by norm_num) (by norm_num)] with n h
    exact h.2.2.1
  · filter_upwards [power_le_floor_power (1/4) (1/3) (by norm_num) (by norm_num)] with n hn
    apply hn.trans
    exact_mod_cast Nat.floor_mono (show scale n ≤ t*scale n from
      le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) ht.le)
  · exact hθ

#print axioms low_from_parity_and_theta
end AsalSecim

namespace AsalSecim
open Filter

/-- Conditional on the explicit source estimates, with both prime windows discharged. -/
theorem stopping_from_prime_estimates (c M A c₁ c₂ M₁ M₂ : ℝ)
    (hc : 0<c) (hM : 0≤M) (hA : 0≤A) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (hM₁ : 0≤M₁) (hM₂ : 0≤M₂) (mv : MVLogCube c M)
    (theta : ∀ᶠ k : ℕ in atTop, |Chebyshev.theta k-k| ≤ A*k/(Real.log k)^3)
    (one : ∀ᶠ n : ℕ in atTop, ∀ k, sliceStart n (countDelta (countEta c₁)) ≤ k →
      k ≤ sliceEnd n → |boxExcess (firstHalf n) k| ≤ M₁*countingError n k c₁ (51/100) 4)
    (two : ∀ t : ℝ, 1<t → ∀ᶠ n : ℕ in atTop, ∀ k, baseCut n t ≤ k →
      k ≤ sliceStart n (countDelta (countEta c₁)) →
      twoBoxBounds n k (M₂*countingError n k c₂ (1+countDelta (countEta c₁)) 8)) :
    StopLimit ∧ ExistsEventually := by
  apply stop_and_prime_from_windows (upper_from_mv_log_cube c M hc hM mv)
  apply low_from_parity_and_theta A hA theta
  intro t ht
  exact parity_from_source_errors t c₁ c₂ M₁ M₂ ht hc₁ hc₂ hM₁ hM₂ one (two t ht)

#print axioms stopping_from_prime_estimates
end AsalSecim

namespace AsalSecim

theorem brocard_root_above_index {n m : ℕ} (hn : 4 ≤ n)
    (he : n.factorial+1=m^2) : n < m := by
  have hfac (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ k.factorial := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih =>
      rw [Nat.factorial_succ]
      calc
        _ = (k+1)*(k+1) := by ring
        _ ≤ (k+1)*k^2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ ≤ _ := Nat.mul_le_mul_left _ ih
  by_contra! hm
  have := Nat.pow_le_pow_left hm 2
  have h := hfac n hn
  omega

/-- The first successful cutoff and a Brocard square root can never coincide. -/
theorem stop_lt_brocard_root {n m p : ℕ} (hn : 4 ≤ n)
    (he : n.factorial+1=m^2) (hs : stop n=some p) : p < m := by
  change (List.range (n+1)).find? _ = some p at hs
  have hpn : p ≤ n := by simpa using List.mem_range.mp (List.mem_of_find?_eq_some hs)
  exact hpn.trans_lt (brocard_root_above_index hn he)

#print axioms stop_lt_brocard_root
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

noncomputable def thetaScale (x : ℝ) := x/(Real.log x)^3

theorem thetaScale_double :
    ∀ᶠ x : ℝ in atTop, thetaScale x ≤ (3/4)*thetaScale (2*x) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8*Real.log 2)),
    eventually_gt_atTop (1:ℝ)] with x hx hx1
  have h0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have h2 : 0 < Real.log (2*x) := Real.log_pos (by linarith)
  have hlog : Real.log (2*x) ≤ 9/8 * Real.log x := by
    rw [Real.log_mul (by norm_num) h0.ne']; linarith
  have hpow := pow_le_pow_left₀ h2.le hlog 3
  unfold thetaScale
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hl _) (pow_pos h2 _)]
  have h := mul_le_mul_of_nonneg_left hpow h0.le
  nlinarith only [h, mul_nonneg h0.le (pow_nonneg hl.le 3)]

/-- Summation of dyadic errors by a contraction; the bound is uniform
on real inputs and uses the elementary Chebyshev bound on the initial range. -/
theorem theta_rate_from_dyadic {D : ℝ} (hD : 0 ≤ D)
    (source : ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta (2*x)-Chebyshev.theta x-x| ≤ D*(x/(Real.log x)^3)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop, |Chebyshev.theta k-k| ≤ A*k/(Real.log k)^3 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (source.and thetaScale_double)
  let X := max 2 B
  have hX : 2 ≤ X := le_max_left .. 
  let Q := (Real.log 4+1)*(Real.log (2*X))^3
  let A := max (3*D) Q
  have hA : 0 ≤ A := (show 0 ≤ 3*D by positivity).trans (le_max_left ..)
  have all (N : ℕ) : ∀ y : ℝ, X ≤ y → ⌊y⌋₊ ≤ N →
      |Chebyshev.theta y-y| ≤ A*thetaScale y := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro y hy hN
      have hy1 : 1 < y := by linarith
      have hy0 : 0 < y := by linarith
      have hl := Real.log_pos hy1
      by_cases hsmall : y < 2*X
      · have hbound : |Chebyshev.theta y-y| ≤ (Real.log 4+1)*y := by
          have ht := Chebyshev.theta_le_log4_mul_x hy0.le
          have ht0 := Chebyshev.theta_nonneg y
          have hc : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          rw [abs_le]; constructor <;> nlinarith [mul_nonneg hc hy0.le]
        have hs := pow_le_pow_left₀ hl.le (Real.log_le_log hy0 hsmall.le) 3
        have hh : (Real.log 4+1)*(Real.log y)^3 ≤ A :=
          (mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_max_right ..)
        apply hbound.trans
        unfold thetaScale
        rw [← mul_div_assoc,le_div_iff₀ (pow_pos hl _)]
        nlinarith only [mul_le_mul_of_nonneg_right hh hy0.le]
      · let x := y/2
        have hx : X ≤ x := by dsimp [x]; linarith
        have hx0 : 0 < x := by linarith
        have hlt : ⌊x⌋₊ < N := by
          have h := Nat.lt_floor_add_one y
          have hxy : x+1 ≤ y := by dsimp [x]; linarith
          have hh := Nat.floor_le hx0.le
          exact_mod_cast (show (⌊x⌋₊:ℝ) < (N:ℝ) by
            have H : (⌊y⌋₊:ℝ) ≤ N := by exact_mod_cast hN
            linarith)
        have prev := ih ⌊x⌋₊ hlt x hx le_rfl
        obtain ⟨inc,scale⟩ := hB x ((le_max_right ..).trans hx)
        have he : 2*x=y := by dsimp [x]; ring
        rw [he] at inc scale
        have hs : 0 ≤ thetaScale y := by unfold thetaScale; positivity
        have hsum := abs_add_le (Chebyshev.theta y-Chebyshev.theta x-x) (Chebyshev.theta x-x)
        rw [show Chebyshev.theta y-Chebyshev.theta x-x+(Chebyshev.theta x-x)=Chebyshev.theta y-y by linarith] at hsum
        change _ ≤ D*thetaScale x at inc
        have hDA : 3*D ≤ A := le_max_left .. 
        calc
          _ ≤ (D+A)*thetaScale x := by linarith
          _ ≤ (D+A)*((3/4)*thetaScale y) := mul_le_mul_of_nonneg_left scale (by linarith)
          _ ≤ A*thetaScale y := by nlinarith only [mul_le_mul_of_nonneg_right hDA hs]
  refine ⟨A,hA,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop X)] with k hk
  simpa [thetaScale,mul_div_assoc] using all k k hk (by simp)

#print axioms theta_rate_from_dyadic
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

/-- The global theta rate used by the lower window follows from the same
source formula as the upper window, just by taking the interval (x,2x]. -/
theorem theta_rate_from_mv (c M : ℝ) (hc : 0<c) (hM : 0≤M)
    (src : MVLogCube c M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop, |Chebyshev.theta k-k| ≤ A*k/(Real.log k)^3 := by
  apply theta_rate_from_dyadic (D := 2*M+12) (by positivity)
  have lenlim := (isLittleO_log_rpow_rpow_atTop (c+21/2) (by norm_num : (0:ℝ)<5/12)).tendsto_div_nhds_zero
  have loglim := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  filter_upwards [src,mv_exp_absorbed c hc,lenlim.eventually_lt_const (by norm_num : (0:ℝ)<1),
    loglim.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (2:ℝ)]
    with x source ex hlen hlog hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  change (Real.log x)^(c+21/2)/x^(5/12:ℝ)<1 at hlen
  have len : x^(7/12:ℝ)*(Real.log x)^(c+21/2) ≤ x := by
    calc
      _ ≤ x^(7/12:ℝ)*x^(5/12:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0.le _)
        linarith [(div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp hlen]
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  let w := x/(Real.log x)^3
  have herr : |Chebyshev.psi (x+x)-Chebyshev.psi x-x| ≤ 2*M*w := by
    apply (source x len le_rfl).trans
    change M*(w+x*_) ≤ 2*M*w
    have hech : x*Real.exp (-((Real.log x/(c*Real.log (Real.log x)))^(1/3:ℝ))) ≤ w := by
      simpa only [w,div_eq_mul_inv] using mul_le_mul_of_nonneg_left ex hx0.le
    nlinarith only [mul_le_mul_of_nonneg_left hech hM]
  have budget := theta_interval_from_psi (show 1≤x by linarith) hx0.le herr
  change (Real.log x)^(4:ℝ)/x^(1/2:ℝ)<1 at hlog
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hlog
  have h4 : (Real.log x)^4 ≤ Real.sqrt x := by linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr hx0)).mp hlog]
  have hsmall : Real.sqrt x*Real.log x ≤ w := by
    change _ ≤ x/(Real.log x)^3
    rw [le_div_iff₀ (pow_pos hl 3)]
    calc
      _ = Real.sqrt x*(Real.log x)^4 := by ring
      _ ≤ Real.sqrt x*Real.sqrt x := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg x)
      _ = _ := Real.mul_self_sqrt hx0.le
  have hroot : Real.sqrt (x+x) ≤ 2*Real.sqrt x := by
    rw [← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x)
  have hlogs : Real.log (x+x) ≤ 2*Real.log x := by
    rw [← two_mul,Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hx]
  have hb := mul_le_mul hroot hlogs (Real.log_nonneg (by linarith)) (by positivity)
  rw [two_mul x]
  change _ ≤ (2*M+12)*w
  nlinarith only [budget,hb,hsmall,mul_nonneg (Real.sqrt_nonneg x) hl.le]

/-- No separate theta, lower-window, upper-window, or cutoff hypothesis. -/
theorem stopping_from_mv_and_sander (c M c₁ c₂ M₁ M₂ : ℝ)
    (hc : 0<c) (hM : 0≤M) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (hM₁ : 0≤M₁) (hM₂ : 0≤M₂) (mv : MVLogCube c M)
    (one : ∀ᶠ n : ℕ in atTop, ∀ k, sliceStart n (countDelta (countEta c₁)) ≤ k →
      k ≤ sliceEnd n → |boxExcess (firstHalf n) k| ≤ M₁*countingError n k c₁ (51/100) 4)
    (two : ∀ t : ℝ, 1<t → ∀ᶠ n : ℕ in atTop, ∀ k, baseCut n t ≤ k →
      k ≤ sliceStart n (countDelta (countEta c₁)) →
      twoBoxBounds n k (M₂*countingError n k c₂ (1+countDelta (countEta c₁)) 8)) :
    StopLimit ∧ ExistsEventually := by
  obtain ⟨A,hA,theta⟩ := theta_rate_from_mv c M hc hM mv
  exact stopping_from_prime_estimates c M A c₁ c₂ M₁ M₂ hc hM hA hc₁ hc₂ hM₁ hM₂ mv theta one two

#print axioms theta_rate_from_mv
#print axioms stopping_from_mv_and_sander
end AsalSecim
namespace AsalSecim
open Filter
open scoped Topology

theorem psi_scaled_cut (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => Chebyshev.psi (a*(n:ℝ))/n) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [Chebyshev.psi]
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := (Chebyshev.tendsto_psi_div_atTop.comp (hn.const_mul_atTop h)).mul_const a
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
  change Chebyshev.psi (a*(n:ℝ))/(a*(n:ℝ))*a = _
  field_simp [h.ne', (by exact_mod_cast hpos.ne' : (n:ℝ) ≠ 0)]

theorem psi_interval_mass_limit (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => (Chebyshev.psi (b*n)-Chebyshev.psi (a*n))/n) atTop (𝓝 (b-a)) := by
  simpa only [sub_div] using (psi_scaled_cut b (ha.trans hab)).sub (psi_scaled_cut a ha)

#print axioms psi_interval_mass_limit
end AsalSecim

namespace AsalSecim.Darboux
open Filter Finset
open scoped Topology

/-- Reciprocal mesh. Cell q is open on the left and closed on the right. -/
noncomputable def cut (K q : ℕ) : ℝ := (K:ℝ)/q
noncomputable def height (K q : ℕ) : ℝ := ((q%K:ℕ):ℝ)/K

noncomputable def cellMass (K q n : ℕ) : ℝ :=
  Chebyshev.psi (cut K q*n)-Chebyshev.psi (cut K (q+1)*n)

noncomputable def cellSum (K q n : ℕ) : ℝ :=
  ∑ d ∈ Ioc ⌊cut K (q+1)*n⌋₊ ⌊cut K q*n⌋₊,
    ArithmeticFunction.vonMangoldt d * Int.fract ((n:ℝ)/d)

theorem cut_decreases (K q : ℕ) (hq : 0 < q) : cut K (q+1) ≤ cut K q := by
  unfold cut
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hq)
  exact_mod_cast Nat.le_succ q

theorem cell_mass_exact (K q n : ℕ) (hq : 0 < q) :
    cellMass K q n = ∑ d ∈ Ioc ⌊cut K (q+1)*n⌋₊ ⌊cut K q*n⌋₊,
      ArithmeticFunction.vonMangoldt d := by
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_right (cut_decreases K q hq) (Nat.cast_nonneg n))
  unfold cellMass Chebyshev.psi
  linarith only [Finset.sum_Ioc_consecutive (fun d => ArithmeticFunction.vonMangoldt d)
    (Nat.zero_le _) h]

theorem fract_cell {K q n d : ℕ} (hK : 0 < K) (hq : 0 < q)
    (hd : d ∈ Ioc ⌊cut K (q+1)*n⌋₊ ⌊cut K q*n⌋₊) :
    height K q ≤ Int.fract ((n:ℝ)/d) ∧ Int.fract ((n:ℝ)/d) < height K q + 1/K := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hd
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hk0 : (0:ℝ)<K := by exact_mod_cast hK
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have a := Nat.lt_of_floor_lt lo
  have b := (Nat.le_floor_iff (show 0 ≤ cut K q*n by unfold cut; positivity)).mp hi
  unfold cut at a b
  push_cast at a
  have l : (q:ℝ)/K ≤ (n:ℝ)/d := by
    apply (div_le_div_iff₀ hk0 hd0).mpr
    field_simp [hq0.ne'] at b
    linarith
  have r : (n:ℝ)/d < ((q:ℝ)+1)/K := by
    apply (div_lt_div_iff₀ hd0 hk0).mpr
    have hq1 : 0 < (q:ℝ)+1 := by linarith
    field_simp [hq1.ne'] at a
    linarith
  have dec : ((q/K:ℕ):ℝ)+height K q = (q:ℝ)/K := by
    unfold height
    field_simp [hk0.ne']
    have h := Nat.mod_add_div q K
    exact_mod_cast (by simpa [Nat.mul_comm,Nat.add_comm] using h : q/K*K+q%K=q)
  have hstep : height K q + 1/K ≤ 1 := by
    unfold height
    rw [← add_div, div_le_one hk0]
    exact_mod_cast Nat.mod_lt q hK
  have hnon : 0 ≤ height K q := by unfold height; positivity
  have eqr : ((q:ℝ)+1)/K = (q:ℝ)/K+1/K := by ring
  have hf : Int.fract ((n:ℝ)/d) = (n:ℝ)/d-((q/K:ℕ):ℝ) := by
    rw [← Int.fract_sub_natCast ((n:ℝ)/d) (q/K)]
    apply Int.fract_eq_self.mpr
    constructor <;> linarith
  rw [hf]; constructor <;> linarith

theorem cell_brackets (K q n : ℕ) (hK : 0<K) (hq : 0<q) :
    height K q*cellMass K q n ≤ cellSum K q n ∧
    cellSum K q n ≤ (height K q+1/K)*cellMass K q n := by
  rw [cell_mass_exact K q n hq]
  unfold cellSum
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro d hd
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (fract_cell hK hq hd).1 (ArithmeticFunction.vonMangoldt_nonneg)
  · rw [mul_comm (height K q+1/K)]
    exact mul_le_mul_of_nonneg_left (fract_cell hK hq hd).2.le (ArithmeticFunction.vonMangoldt_nonneg)

theorem finite_darboux_limit (K : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ q ∈ S, 0<q) :
    Tendsto (fun n : ℕ => (∑ q ∈ S, w q * cellMass K q n)/n) atTop
      (𝓝 (∑ q ∈ S, w q*(cut K q-cut K (q+1)))) := by
  simp_rw [Finset.sum_div, mul_div_assoc]
  apply tendsto_finsetSum
  intro q hq
  exact (psi_interval_mass_limit _ _ (by unfold cut; positivity) (cut_decreases K q (hS q hq))).const_mul (w q)

#print axioms fract_cell
#print axioms cell_brackets
#print axioms finite_darboux_limit
end AsalSecim.Darboux

namespace AsalSecim.Darboux
open Filter Finset
open scoped Topology

noncomputable def F (n : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d*Int.fract ((n:ℝ)/d)

theorem prefix_bounds (n : ℕ) (x : ℝ) : 0 ≤ F n x ∧ F n x ≤ Chebyshev.psi x := by
  unfold F Chebyshev.psi
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Int.fract_nonneg _)
  · apply sum_le_sum
    intro d _
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (Int.fract_lt_one _).le

theorem cellSum_diff (K q n : ℕ) (hq : 0<q) :
    cellSum K q n = F n (cut K q*n)-F n (cut K (q+1)*n) := by
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_right (cut_decreases K q hq) (Nat.cast_nonneg n))
  unfold cellSum F
  linarith only [Finset.sum_Ioc_consecutive (fun d : ℕ => ArithmeticFunction.vonMangoldt d*Int.fract ((n:ℝ)/d))
    (Nat.zero_le _) h]

noncomputable def lowerSum (K L n : ℕ) : ℝ :=
  ∑ i ∈ range L, height K (K+i)*cellMass K (K+i) n

theorem whole_mesh (K L n : ℕ) (hk : 0<K) :
    let y := cut K (K+L)*n
    lowerSum K L n ≤ F n n-F n y ∧
    F n n-F n y ≤ lowerSum K L n + (1/(K:ℝ))*(Chebyshev.psi n-Chebyshev.psi y) := by
  induction L with
  | zero =>
    simp [lowerSum,cut, Nat.ne_of_gt hk]
  | succ L ih =>
    obtain ⟨il,iu⟩ := ih
    obtain ⟨lo,up⟩ := cell_brackets K (K+L) n hk (by omega)
    rw [cellSum_diff _ _ _ (by omega)] at lo up
    unfold cellMass at lo up
    have hrec : lowerSum K (L+1) n = lowerSum K L n + height K (K+L)*cellMass K (K+L) n := sum_range_succ _ _
    change lowerSum K (L+1) n ≤ F n n-F n (cut K (K+L+1)*n) ∧
      F n n-F n (cut K (K+L+1)*n) ≤ lowerSum K (L+1) n + (1/(K:ℝ))*(Chebyshev.psi n-Chebyshev.psi (cut K (K+L+1)*n))
    rw [hrec]
    unfold cellMass
    constructor <;> linarith

noncomputable def endpoint (K : ℕ) : ℝ := 1/((K:ℝ)+1)

theorem mesh_end (K : ℕ) (hk : 0<K) : cut K (K+K*K) = endpoint K := by
  unfold cut endpoint
  push_cast
  have hk0 : (0:ℝ)<K := by exact_mod_cast hk
  field_simp
  ring

theorem normalized_brackets (K n : ℕ) (hk : 0<K) :
    lowerSum K (K*K) n/n ≤ F n n/n ∧ F n n/n ≤ lowerSum K (K*K) n/n +
      (Chebyshev.psi (endpoint K*n)/n + (1/(K:ℝ))*(Chebyshev.psi n/n)) := by
  obtain ⟨hl,hu⟩ := whole_mesh K (K*K) n hk
  rw [mesh_end K hk] at hl hu
  obtain ⟨f0,fup⟩ := prefix_bounds n (endpoint K*n)
  have hp := Chebyshev.psi_nonneg (endpoint K*n)
  have hnon : (0:ℝ) ≤ (1:ℝ)/K := by positivity
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n); linarith
  · rw [show lowerSum K (K*K) n/n + _ = (lowerSum K (K*K) n +
        Chebyshev.psi (endpoint K*n)+(1/(K:ℝ))*Chebyshev.psi n)/n by ring]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    nlinarith only [hu,fup,mul_nonneg hnon hp]

/-- The weighted fractional-part correction has a limit under Mathlib's PNT. -/
theorem fractional_average_converges :
    ∃ c : ℝ, Tendsto (fun n : ℕ => F n n/n) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have hkR : 0 < (k:ℝ) := lt_trans (by positivity : (0:ℝ)<4/ε) hk
  have hkN : 0<k := by exact_mod_cast hkR
  have heK : 4 < ε*(k:ℝ) := by linarith [(div_lt_iff₀ he).mp hk]
  let C := ∑ i ∈ range (k*k), height k (k+i)*(cut k (k+i)-cut k (k+i+1))
  have lowlim : Tendsto (fun n : ℕ => lowerSum k (k*k) n/n) atTop (𝓝 C) := by
    unfold lowerSum
    simp_rw [Finset.sum_div,mul_div_assoc]
    apply tendsto_finsetSum
    intro i _
    exact (psi_interval_mass_limit _ _ (by unfold cut; positivity)
      (cut_decreases k (k+i) (by omega))).const_mul _
  have total : Tendsto (fun n : ℕ => Chebyshev.psi n/n) atTop (𝓝 1) := by
    simpa using psi_scaled_cut 1 (by norm_num)
  have err := (psi_scaled_cut (endpoint k) (by unfold endpoint; positivity)).add
    (total.const_mul (1/(k:ℝ)))
  have hup := lowlim.add err
  have E : endpoint k+1/(k:ℝ) < ε/2 := by
    have h1 := one_div_le_one_div_of_le hkR (show (k:ℝ) ≤ k+1 by linarith)
    unfold endpoint
    have h2 : (1:ℝ)/k < ε/4 := (div_lt_iff₀ hkR).mpr (by linarith)
    linarith
  have hev : ∀ᶠ n : ℕ in atTop, C-ε/4 < F n n/n ∧ F n n/n < C+3*ε/4 := by
    have h1 := lowlim.eventually_const_lt (show C-ε/4<C by linarith)
    have h2 := hup.eventually_lt_const (show C+(endpoint k+1/(k:ℝ)*1)<C+3*ε/4 by linarith)
    filter_upwards [h1,h2] with n hn hm
    obtain ⟨a,b⟩ := normalized_brackets k n hkN
    exact ⟨hn.trans_le a,b.trans_lt hm⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [Real.dist_eq, abs_lt]
  obtain ⟨ml,mu⟩ := hN m hm
  obtain ⟨nl,nu⟩ := hN n hn
  constructor <;> linarith

#print axioms normalized_brackets
#print axioms fractional_average_converges
end AsalSecim.Darboux

namespace AsalSecim.Darboux
open Finset Filter
open scoped Topology

theorem weighted_floor_factorial (n : ℕ) :
    ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d*(n/d : ℕ) = Real.log (n.factorial:ℝ) := by
  classical
  rw [← Real.sum_log_eq_log_factorial]
  calc
    _ = ∑ d ∈ Ioc 0 n, ∑ m ∈ Ioc 0 n, if d ∣ m then ArithmeticFunction.vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter]
      simp [Nat.Ioc_filter_dvd_card_eq_div,mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
      congr 1
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      obtain ⟨hm0,hmn⟩ := mem_Ioc.mp hm
      constructor
      · exact fun h => ⟨h.2,hm0.ne'⟩
      · intro h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm0,(Nat.le_of_dvd hm0 h.1).trans hmn⟩,h.1⟩

noncomputable def mangoldtHarmonic (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d

theorem harmonic_exact (n : ℕ) (hn : 0<n) :
    mangoldtHarmonic n = Real.log (n.factorial:ℝ)/n + F n n/n := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← add_div, eq_div_iff hnR, ← weighted_floor_factorial]
  unfold mangoldtHarmonic F
  rw [Nat.floor_natCast, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  have h : (↑(n/d : ℕ):ℝ) + Int.fract ((n:ℝ)/d) = (n:ℝ)/d := by
    unfold Int.fract
    rw [Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_ediv]
    rw [Int.cast_natCast]; ring
  linear_combination (norm := ring_nf) -(ArithmeticFunction.vonMangoldt d)*h

noncomputable def stirR (n : ℕ) : ℝ :=
  (Real.log (n.factorial : ℝ) - (n : ℝ)*Real.log (n : ℝ) + (n : ℝ)) / (n : ℝ)
theorem factorial_error_zero : Tendsto stirR atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp hn
  have hS : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have h1 := hS.mul hi
  have h2 := (hi.const_mul (Real.log 2)).add hl
  have hlim : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)*(n:ℝ)⁻¹ +
      (Real.log 2*(n:ℝ)⁻¹ + Real.log (n:ℝ)/(n:ℝ))/2) atTop (𝓝 0) := by
    simpa using h1.add (h2.div_const 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hpos
  have hp : (0:ℝ) < n := by exact_mod_cast hpos
  unfold stirR
  rw [Stirling.log_stirlingSeq_formula n, Real.log_mul (by norm_num) hp.ne',
      Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hp.ne'] <;> ring

theorem mangoldt_harmonic_constant :
    ∃ c : ℝ, Tendsto (fun n : ℕ => mangoldtHarmonic n - Real.log n) atTop (𝓝 c) := by
  obtain ⟨c,h⟩ := fractional_average_converges
  refine ⟨c-1,?_⟩
  have H := (factorial_error_zero.add h).sub_const 1
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [harmonic_exact n hn]
  unfold stirR
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  <;> ring

#print axioms weighted_floor_factorial
#print axioms harmonic_exact
#print axioms mangoldt_harmonic_constant
end AsalSecim.Darboux

namespace AsalSecim.Darboux
open Filter Finset
open scoped Topology

noncomputable def primeWeight (k : ℕ) : ℝ := (if k.Prime then Real.log k else 0)/k
noncomputable def primePrefix (k : ℕ) := ∑ d ∈ Ioc 0 k, primeWeight d
noncomputable def nonprimeWeight (k : ℕ) : ℝ :=
  (if k.Prime then 0 else ArithmeticFunction.vonMangoldt k)/k

theorem prime_harmonic_constant :
    ∃ c : ℝ, Tendsto (fun n : ℕ => primePrefix n-Real.log n) atTop (𝓝 c) := by
  have hs : Summable nonprimeWeight := by
    have src := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    apply src.congr
    intro n
    have hm : (n : ZMod 1) = 0 := Subsingleton.elim .. 
    simp [nonprimeWeight, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,hm]
  obtain ⟨c,hc⟩ := mangoldt_harmonic_constant
  have H := hc.sub (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  refine ⟨_,H.congr fun n => ?_⟩
  have haux : ∑ d ∈ range (n+1), nonprimeWeight d = ∑ d ∈ Ioc 0 n, nonprimeWeight d := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (a:=0) (Nat.zero_le n)]
    simp [nonprimeWeight]
  change mangoldtHarmonic n - Real.log n - (∑ d ∈ range (n+1), nonprimeWeight d) = _
  rw [haux, sub_right_comm]
  unfold mangoldtHarmonic primePrefix
  rw [← sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.Prime
  · simp [nonprimeWeight,primeWeight,hd,ArithmeticFunction.vonMangoldt_apply_prime hd]
  · simp [nonprimeWeight,primeWeight,hd]

/-- Any two real endpoints tending to infinity; no restriction on their ratio. -/
theorem unrestricted_prime_window (T Y : ℕ → ℝ) (ht : Tendsto T atTop atTop)
    (hy : Tendsto Y atTop atTop) :
    Tendsto (fun n => primePrefix ⌊Y n⌋₊-primePrefix ⌊T n⌋₊-Real.log (Y n/T n)) atTop (𝓝 0) := by
  obtain ⟨c,H⟩ := prime_harmonic_constant
  have realEnd (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) :
      Tendsto (fun n => primePrefix ⌊u n⌋₊-Real.log (u n)) atTop (𝓝 c) := by
    have h1 := H.comp (tendsto_nat_floor_atTop.comp hu)
    have h2 : Tendsto (fun n => Real.log ((⌊u n⌋₊:ℝ)/u n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp
        ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hu)
    have h := h1.add h2
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hu.eventually (eventually_ge_atTop 1)] with n hn
    change _ - _ + _ = _
    rw [Real.log_div (by exact_mod_cast (Nat.floor_pos.mpr hn).ne') (by linarith : u n ≠ 0)]
    dsimp [Function.comp_def]
    ring
  have res := (realEnd Y hy).sub (realEnd T ht)
  rw [sub_self] at res
  apply res.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hy.eventually (eventually_gt_atTop 0)] with n hT hY
  rw [Real.log_div hY.ne' hT.ne']; ring

#print axioms prime_harmonic_constant
#print axioms unrestricted_prime_window
end AsalSecim.Darboux

namespace AsalSecim
open Filter
open scoped Topology

theorem mass_eq_primePrefix (b r : ℕ) :
    ThetaWindow.mass b r = Darboux.primePrefix (b+r)-Darboux.primePrefix b := by
  induction r with
  | zero => simp [ThetaWindow.mass]
  | succ r ih =>
    unfold ThetaWindow.mass at *
    rw [Finset.sum_range_succ, ih]
    unfold Darboux.primePrefix
    rw [show b+r.succ=(b+r)+1 by omega, Finset.sum_Ioc_succ_top (by omega : 0 ≤ b+r)]
    simp only [ThetaWindow.primeLog,Darboux.primeWeight]
    ring

/-- Only the centered, factorial-valuation parity discrepancy remains below Y. -/
theorem low_from_parity_alone
    (hp : ∀ t : ℝ, 1 < t → Tendsto (fun n => parityWindow n (baseCut n t) (sliceEnd n)) atTop (𝓝 0)) :
    LowPrimeEstimate paperK := by
  apply low_from_parity_and_mass hp
  intro t ht
  have hT : Tendsto (fun n => t*scale n) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
       (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul_atTop (by linarith)
  have hord : ∀ᶠ n : ℕ in atTop, t*scale n ≤ yCut n (paperK n) := by
    filter_upwards [hT.eventually (eventually_ge_atTop (1:ℝ)), paperK_geometry (2*t) (by linarith)] with n hn hg
    have hf := Nat.lt_floor_add_one ((2*t)*scale n)
    linarith only [hn,hf,hg.2.1]
  apply (Darboux.unrestricted_prime_window _ _ hT (tendsto_atTop_mono' atTop hord hT)).congr'
  filter_upwards [hord] with n h
  have hb : baseCut n t ≤ sliceEnd n := Nat.floor_mono h
  rw [mass_eq_primePrefix,Nat.add_sub_of_le hb]
  rfl

#print axioms low_from_parity_alone
end AsalSecim

namespace AsalSecim
open Filter
open scoped Topology

theorem theta_at_divisor (d : ℝ) (hd : 0<d) :
    Tendsto (fun n : ℕ => Chebyshev.theta ((n:ℝ)/d)/n) atTop (𝓝 (1/d)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := (Chebyshev.tendsto_theta_div_atTop.comp (hn.atTop_div_const hd)).div_const d
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
  change Chebyshev.theta ((n:ℝ)/d)/((n:ℝ)/d)/d = _
  field_simp [hd.ne', (by exact_mod_cast hpos.ne' : (n:ℝ) ≠ 0)]

theorem high_fixed_divisions (k : ℕ) (hk : 0<k) : HighPrimeEstimate (fun _ => k) := by
  have hb (j : ℕ) : Tendsto (fun n => oddBlock n j) atTop (𝓝 (unitWeight j)) := by
    let m : ℝ := ((2*j+1:ℕ):ℝ)
    have hm : 0 < m := by dsimp [m]; positivity
    have h := ((theta_at_divisor m hm).sub (theta_at_divisor (m+1) (by linarith))).const_mul m
    have eqc : m*(1/m-1/(m+1)) = unitWeight j := by
      dsimp [m]; push_cast
      convert odd_block_weight j using 1 <;> ring
    rw [eqc] at h
    apply h.congr
    intro n
    rw [oddBlock_prime_log,blockPrimeLog_eq_theta _ _ (by omega)]
    change m*(_/_-_/_) = m*(_-_)/_
    ring
  intro t ht
  have h := (tendsto_finsetSum (Finset.range k) (fun j _ => hb j)).sub_const ((harmonic k:ℝ)/2)
  rw [sum_unitWeight, sub_self] at h
  apply h.congr'
  filter_upwards [paperK_tendsto.eventually (eventually_ge_atTop k), paperK_geometry t ht] with n hkn geom
  have hy : yCut n (paperK n) ≤ yCut n k := by
    unfold yCut
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    gcongr
  have hsq := geom.2.2.trans (pow_le_pow_left₀ (show 0 ≤ yCut n (paperK n) by unfold yCut; positivity) hy 2)
  rw [exact_high_blocks hk (geom.2.1.trans hy) hsq]

#print axioms high_fixed_divisions
end AsalSecim



namespace AsalSecim.HalfApprox
open Finset
open scoped BigOperators

/-- The value at the middle binomial index is split equally between the two halves. -/
noncomputable def vote (m j : ℕ) : ℝ := if j < m then 0 else if m < j then 1 else 1 / 2

def weight (m j : ℕ) (a b : ℝ) : ℝ :=
  a^j * b^(2*m-j) * (2*m).choose j

noncomputable def approxHalf (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range (2*m+1), vote m j * weight m j ((1+u)/2) ((1-u)/2)

theorem small_power {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) {m j : ℕ} (hj : j ≤ m) :
    a^j * b^(2*m-j) ≤ (a*b)^m := by
  have ha := hb.trans h
  rw [show 2*m-j=m+(m-j) by omega, pow_add, mul_pow]
  calc
    a^j * (b^m * b^(m-j)) = a^j * b^(m-j) * b^m := by ring
    _ ≤ a^j * a^(m-j) * b^m := by gcongr
    _ = a^m * b^m := by rw [← pow_add, Nat.add_sub_of_le hj]

theorem binomial_budget (a b : ℝ) (m : ℕ) :
    (∑ j ∈ range (2*m+1), (a*b)^m * ((2*m).choose j : ℝ)) = (4*a*b)^m := by
  rw [← mul_sum]
  have hc : (∑ j ∈ range (2*m+1), ((2*m).choose j : ℝ)) = (2:ℝ)^(2*m) := by
    exact_mod_cast Nat.sum_range_choose (2*m)
  rw [hc, pow_mul, ← mul_pow]
  ring_nf

/-- A polynomial majorant for the pointwise error. Either boundary convention is allowed at u=0. -/
theorem indicator_bound (m : ℕ) (P : Prop) [Decidable P] (u : ℝ)
    (hu : -1 ≤ u ∧ u ≤ 1) (hyes : P → 0 ≤ u) (hno : ¬P → u ≤ 0) :
    |(if P then (1:ℝ) else 0) - approxHalf m u| ≤ (1-u^2)^m := by
  let a := (1+u)/2
  let b := (1-u)/2
  have ha : 0 ≤ a := by dsimp [a]; linarith [hu.1]
  have hb : 0 ≤ b := by dsimp [b]; linarith [hu.2]
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hw : (∑ j ∈ range (2*m+1), weight m j a b) = 1 := by
    simp only [weight, ← add_pow, hab, one_pow]
  let I : ℝ := if P then 1 else 0
  change |I - ∑ j ∈ range (2*m+1), vote m j * weight m j a b| ≤ _
  have he : (∑ j ∈ range (2*m+1), (I-vote m j)*weight m j a b) =
      I - ∑ j ∈ range (2*m+1), vote m j * weight m j a b := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hw, mul_one]
  rw [← he]
  calc
    _ ≤ ∑ j ∈ range (2*m+1), |(I-vote m j)*weight m j a b| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ range (2*m+1), (a*b)^m * ((2*m).choose j : ℝ) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ 2*m := by simpa using hj
      have hw0 : 0 ≤ weight m j a b := by unfold weight; positivity
      have hbound (hsmall : a^j*b^(2*m-j) ≤ (a*b)^m) (hv : |I-vote m j| ≤ 1) :
          |(I-vote m j)*weight m j a b| ≤ (a*b)^m * ((2*m).choose j : ℝ) := by
        rw [abs_mul, abs_of_nonneg hw0]
        exact (mul_le_mul_of_nonneg_right hv hw0).trans (by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hsmall (by positivity))
      by_cases hP : P
      · by_cases h : m < j
        · simp [I, hP, vote, h, Nat.not_lt_of_ge h.le]; positivity
        · apply hbound (small_power hb (by dsimp [a,b]; linarith [hyes hP]) (by omega))
          simp [I,hP,vote,h]; split <;> norm_num
      · by_cases h : j < m
        · simp [I,hP,vote,h]; positivity
        · have hside := small_power ha (show a ≤ b by dsimp [a,b]; linarith [hno hP])
                (m := m) (j := 2*m-j) (by omega)
          rw [show 2*m-(2*m-j)=j by omega, mul_comm (b^_) (a^_), mul_comm b a] at hside
          apply hbound hside
          simp [I,hP,vote,h]; split <;> norm_num
    _ = _ := by rw [binomial_budget]; congr 1; dsimp [a,b]; ring

noncomputable def phase (x : ℝ) := 2 * Real.pi * Int.fract x
noncomputable def bit (x : ℝ) : ℝ := if Int.fract x < 1/2 then 1 else 0
noncomputable def smooth (m : ℕ) (x : ℝ) := approxHalf m (Real.sin (phase x))
noncomputable def envelope (m : ℕ) (x : ℝ) := (Real.cos (phase x)^2)^m

theorem half_error (m : ℕ) (x : ℝ) :
    |bit x - smooth m x| ≤ envelope m x := by
  have h := indicator_bound m (Int.fract x < 1/2) (Real.sin (phase x))
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    (fun hx => Real.sin_nonneg_of_nonneg_of_le_pi
      (by unfold phase; positivity [Int.fract_nonneg x])
      (by unfold phase; nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.le)]))
    (fun hx => by
      have hf := Int.fract_lt_one x
      have hp := Real.pi_pos
      have h1 : 1/2 ≤ Int.fract x := le_of_not_gt hx
      have he : Real.sin (phase x) = -Real.sin (phase x-Real.pi) := by
        simp
      rw [he, neg_nonpos]
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> unfold phase <;>
        nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h1), mul_nonneg hp.le (sub_nonneg.mpr hf.le)])
  have hid := Real.sin_sq_add_cos_sq (phase x)
  simpa only [bit, smooth, envelope, show 1-Real.sin (phase x)^2=Real.cos (phase x)^2 by linarith] using h

#print axioms indicator_bound
#print axioms half_error
end AsalSecim.HalfApprox


namespace AsalSecim.HalfApprox
open Finset

theorem divisor_logs (q : ℕ) (hq : 0 < q) :
    ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
  have hpos : ∀ p ∈ q.primeFactors, (0:ℝ) < p := fun p hp => by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  apply Real.log_le_log (prod_pos hpos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

/-- Uniform control of the primes which divide an integer in a short translated interval. -/
theorem shifted_window (n D P : ℕ) (hD : D < n) (hP : 0 < P)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ P ≤ p ∧
        ∃ q ∈ Icc (n-D) (n+D), p ∣ q) :
    ∑ p ∈ s, Real.log p / p ≤ (2*D+1:ℕ) * Real.log (n+D:ℕ) / P := by
  have hpp : (0:ℝ) < P := by exact_mod_cast hP
  have hqpos (q : ℕ) (hq : q ∈ Icc (n-D) (n+D)) : 0 < q := by
    have := (mem_Icc.mp hq).1; omega
  have hlog (p : ℕ) : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  have htotal : ∑ p ∈ s, Real.log p ≤ ∑ q ∈ Icc (n-D) (n+D), Real.log (n+D:ℕ) := by
    calc
      _ ≤ ∑ p ∈ s, ∑ q ∈ Icc (n-D) (n+D), if p ∣ q then Real.log p else 0 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨q,hq,hd⟩ := (hs p hp).2.2
        have hh := single_le_sum (f := fun q : ℕ => if p ∣ q then Real.log p else 0)
          (fun q (_ : q ∈ Icc (n-D) (n+D)) => by split <;> simp [hlog]) hq
        simpa [hd] using hh
      _ = ∑ q ∈ Icc (n-D) (n+D), ∑ p ∈ s, if p ∣ q then Real.log p else 0 := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        rw [← sum_filter]
        have hsub : s.filter (· ∣ q) ⊆ q.primeFactors := by
          intro p hp
          obtain ⟨hps,hd⟩ := mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨(hs p hps).1,hd,(hqpos q hq).ne'⟩
        exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hlog p)).trans
          ((divisor_logs q (hqpos q hq)).trans (Real.log_le_log (by exact_mod_cast hqpos q hq)
            (by exact_mod_cast (mem_Icc.mp hq).2)))
  have hcard : (Icc (n-D) (n+D)).card = 2*D+1 := by rw [Nat.card_Icc]; omega
  simp only [sum_const, nsmul_eq_mul, hcard] at htotal
  calc
    _ ≤ ∑ p ∈ s, Real.log p / P := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (hlog p) hpp (by exact_mod_cast (hs p hp).2.1)
    _ = (∑ p ∈ s, Real.log p) / P := (sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right htotal hpp.le

theorem near_multiple (n p D : ℕ) (hp : p.Prime)
    (h : n%p ≤ D ∨ p-n%p ≤ D) :
    ∃ q ∈ Icc (n-D) (n+D), p ∣ q := by
  have rem := Nat.mod_lt n hp.pos
  have hdiv : p ∣ n-n%p := Nat.dvd_sub_mod ..
  have hle := Nat.mod_le n p
  rcases h with h|h
  · exact ⟨n-n%p, mem_Icc.mpr ⟨by omega,by omega⟩,hdiv⟩
  · exact ⟨n-n%p+p,mem_Icc.mpr ⟨by omega,by omega⟩,dvd_add hdiv (dvd_refl p)⟩

theorem boundary_primes (n D P : ℕ) (hD : D < n) (hP : 0 < P) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ P ≤ p ∧ (n%p ≤ D ∨ p-n%p ≤ D)) :
    ∑ p ∈ s, Real.log p / p ≤ (2*D+1:ℕ) * Real.log (n+D:ℕ) / P :=
  shifted_window n D P hD hP s (fun p hp =>
    ⟨(hs p hp).1,(hs p hp).2.1,near_multiple n p D (hs p hp).1 (hs p hp).2.2⟩)

#print axioms boundary_primes
end AsalSecim.HalfApprox


namespace AsalSecim.HalfApprox
open Filter Finset
open scoped Topology

noncomputable def xPhase (n p : ℕ) : ℝ := ((n:ℝ)/2)/p
noncomputable def yPhase (n p : ℕ) : ℝ := ((n:ℝ)/2)/(p:ℝ)^2

/-- Keep the second parity exact. This avoids paying a boundary error at every p above sqrt n. -/
noncomputable def signedApprox (m n p : ℕ) : ℝ :=
  (smooth m (xPhase n p)-1/2) * (1-2*bit (yPhase n p))

theorem signed_error {n p : ℕ} (m : ℕ) (hp : p.Prime) (hc : n < p^3) :
    |centeredPrime (fun q => exponent n q % 2 = 1) p - signedApprox m n p| ≤
      envelope m (xPhase n p) := by
  classical
  have h := half_error m (xPhase n p)
  have he := (exponent_odd_boxes hp hc).trans (odd_boxes_sander_iff n p hp.pos)
  change exponent n p % 2 = 1 ↔
    (¬ Int.fract (xPhase n p) < 1/2) ∧ Int.fract (yPhase n p) < 1/2 ∨
      Int.fract (xPhase n p) < 1/2 ∧ ¬ Int.fract (yPhase n p) < 1/2 at he
  by_cases hx : Int.fract (xPhase n p) < 1/2 <;> by_cases hy : Int.fract (yPhase n p) < 1/2
  all_goals
    simp only [centeredPrime, hp, he, signedApprox, bit, hx, hy, not_true_eq_false,
      not_false_eq_true, and_true, and_false,
      or_true, or_false, ite_true, ite_false] at h ⊢
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1,h.2]

noncomputable def weightedWindow (_n L R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (R-L), if (L+i+1).Prime then f (L+i+1) * logPrimeWeight (L+i+1) else 0

theorem window_error (m n L R : ℕ) (hc : ∀ p : ℕ, L < p → n < p^3) :
    |parityWindow n L R - weightedWindow n L R (signedApprox m n)| ≤
      weightedWindow n L R (fun p => envelope m (xPhase n p)) := by
  classical
  unfold parityWindow weightedWindow
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  by_cases hp : (L+i+1).Prime
  · simp only [hp, ite_true, ← sub_mul, abs_mul]
    have hw : 0 ≤ logPrimeWeight (L+i+1) := by
      unfold logPrimeWeight
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L+i+1 by omega))) (by positivity)
    rw [abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (signed_error m hp (hc _ (by omega))) hw
  · simp [centeredPrime, hp]

theorem low_from_smooth (degree : ℕ → ℕ)
    (main : ∀ t : ℝ, 1<t → Tendsto (fun n => weightedWindow n (baseCut n t) (sliceEnd n)
      (signedApprox (degree n) n)) atTop (𝓝 0))
    (boundary : ∀ t : ℝ, 1<t → Tendsto (fun n => weightedWindow n (baseCut n t) (sliceEnd n)
      (fun p => envelope (degree n) (xPhase n p))) atTop (𝓝 0)) :
    LowPrimeEstimate paperK := by
  apply low_from_parity_alone
  intro t ht
  have hgeometry := base_geometry t 0 ht (by norm_num)
  have hdiff := squeeze_zero_norm' (by
    filter_upwards [hgeometry] with n hn
    rw [Real.norm_eq_abs]
    exact window_error (degree n) n (baseCut n t) (sliceEnd n) hn.2.2) (boundary t ht)
  simpa using hdiff.add (main t ht)

#print axioms signed_error
#print axioms window_error
#print axioms low_from_smooth
end AsalSecim.HalfApprox


namespace AsalSecim.HalfApprox

/-- Bernstein's inequality for the explicit error envelope, in rational form. -/
theorem envelope_decay (z : ℝ) (m : ℕ) :
    (1+(m:ℝ)*Real.sin z^2) * (Real.cos z^2)^m ≤ 1 := by
  let s := Real.sin z^2
  let c := Real.cos z^2
  have hs : 0 ≤ s := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _
  have hsc : s+c=1 := Real.sin_sq_add_cos_sq _
  calc
    _ ≤ (1+s)^m * c^m :=
      mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ s) m) (pow_nonneg hc _)
    _ = ((1+s)*c)^m := (mul_pow ..).symm
    _ ≤ 1 := by
      apply pow_le_one₀ (mul_nonneg (by linarith) hc)
      nlinarith [sq_nonneg s]

theorem phase_remainder (n p : ℕ) (hp : 0 < p) :
    |Real.sin (phase (((n:ℝ)/2)/p))| =
      Real.sin (Real.pi * (n%p:ℕ) / p) := by
  let x := ((n:ℝ)/2)/p
  have he : phase x = 2*Real.pi*x - (⌊x⌋:ℝ)*(2*Real.pi) := by unfold phase Int.fract; ring
  change |Real.sin (phase x)| = _
  rw [he, Real.sin_sub_int_mul_two_pi]
  have hsplit : ((n%p:ℕ):ℝ)+(p:ℝ)*(n/p:ℕ)=n := by exact_mod_cast Nat.mod_add_div n p
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have he' : 2*Real.pi*x = Real.pi*(n%p:ℕ)/p + (n/p:ℕ)*Real.pi := by
    dsimp [x]; field_simp; nlinarith [congrArg (fun a : ℝ => Real.pi*a) hsplit]
  rw [he', Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  apply (div_le_iff₀ hp').mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt n hp).le) Real.pi_pos.le

theorem chord_remainder (n p : ℕ) (hp : 0 < p) :
    2 * (min (n%p) (p-n%p):ℕ) / p ≤ |Real.sin (phase (((n:ℝ)/2)/p))| := by
  rw [phase_remainder n p hp]
  let r := n%p
  have hr : r ≤ p := (Nat.mod_lt n hp).le
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have half (a : ℕ) (ha : 2*a ≤ p) :
      2*(a:ℝ)/p ≤ Real.sin (Real.pi*a/p) := by
    have ha' : (2:ℝ)*a ≤ p := by exact_mod_cast ha
    have hh := Real.mul_le_sin (x := Real.pi*a/p) (by positivity) (by
      apply (div_le_iff₀ hp').mpr
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ha')])
    convert hh using 1 <;> field_simp <;> ring
  change 2*(min r (p-r):ℕ)/p ≤ Real.sin (Real.pi*r/p)
  by_cases h : r ≤ p-r
  · rw [min_eq_left h]; exact half r (by omega)
  · rw [min_eq_right (by omega : p-r ≤ r)]
    have hid : Real.pi*(p-r:ℕ)/p = Real.pi-Real.pi*r/p := by
      rw [Nat.cast_sub hr]; field_simp <;> ring
    have hh := half (p-r) (by omega)
    rwa [hid, Real.sin_pi_sub] at hh

#print axioms envelope_decay
#print axioms chord_remainder
end AsalSecim.HalfApprox


namespace AsalSecim.HalfApprox
open Finset

def remainderDist (n p : ℕ) := min (n%p) (p-n%p)

theorem envelope_off_boundary (h n p : ℕ) (hp : 0 < p) :
    4*(h:ℝ)*(remainderDist n p:ℝ)*envelope (h^2) (xPhase n p) ≤ p := by
  let z := phase (xPhase n p)
  let e := envelope (h^2) (xPhase n p)
  have he : 0 ≤ e := by dsimp [e,envelope]; positivity
  have hc := chord_remainder n p hp
  change 2*(remainderDist n p:ℝ)/p ≤ (abs (Real.sin z)) at hc
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hch := (div_le_iff₀ hp').mp hc
  have hd := envelope_decay z (h^2)
  push_cast at hd
  change (1+(h:ℝ)^2*Real.sin z^2)*e ≤ 1 at hd
  have hm : 2*(h:ℝ)*(abs (Real.sin z))*e ≤ 1 := by
    calc
      _ ≤ (1+(h:ℝ)^2*Real.sin z^2)*e := by
        apply mul_le_mul_of_nonneg_right _ he
        nlinarith [sq_nonneg ((h:ℝ)*(abs (Real.sin z))-1), sq_abs (Real.sin z),
          show ((h:ℝ)*(abs (Real.sin z)))^2 = (h:ℝ)^2*Real.sin z^2 by rw [mul_pow,sq_abs]]
      _ ≤ 1 := hd
  change 4*(h:ℝ)*(remainderDist n p:ℝ)*e ≤ p
  calc
    _ = (2*(remainderDist n p:ℝ))*(2*h*e) := by ring
    _ ≤ ((abs (Real.sin z))*p)*(2*h*e) := mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (2*h*(abs (Real.sin z))*e)*p := by ring
    _ ≤ p := by simpa using mul_le_mul_of_nonneg_right hm hp'.le

theorem fiber_logs (n r : ℕ) (hr : r < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ remainderDist n p = r) :
    ∑ p ∈ s, Real.log p ≤ 2*Real.log (2*n:ℕ) := by
  let q := (n-r)*(n+r)
  have hn : 0 < n := by omega
  have hq : 0 < q := by dsimp [q]; exact Nat.mul_pos (by omega) (by omega)
  have hsub : s ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hprime,he⟩ := hs p hp
    have hmod : n%p ≤ n := Nat.mod_le .. 
    have hdiv : p ∣ n-n%p := Nat.dvd_sub_mod ..
    apply Nat.mem_primeFactors.mpr ⟨hprime,?_,hq.ne'⟩
    unfold remainderDist at he
    rcases le_total (n%p) (p-n%p) with hl|hl
    · rw [min_eq_left hl] at he
      exact dvd_mul_of_dvd_left (he ▸ hdiv) _
    · rw [min_eq_right hl] at he
      have : n+r = n-n%p+p := by have := Nat.mod_lt n hprime.pos; omega
      exact dvd_mul_of_dvd_right (this ▸ dvd_add hdiv (dvd_refl p)) _
  have hbound : q ≤ (2*n)^2 := by
    dsimp [q]; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log p) hsub
    (fun p _ _ => Real.log_natCast_nonneg p)).trans (divisor_logs q hq)
  apply hh.trans
  calc
    _ ≤ Real.log (((2*n:ℕ):ℝ)^2) := Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hbound)
    _ = _ := by rw [Real.log_pow]; norm_num

theorem fiber_zero (n P : ℕ) (hn : 0 < n) (hP : 0 < P) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ P ≤ p ∧ remainderDist n p = 0) :
    ∑ p ∈ s, Real.log p / p ≤ Real.log n / P := by
  convert boundary_primes n 0 P hn hP s (fun p hp => ?_) using 1 <;> try simp
  obtain ⟨hp',hl,he⟩ := hs p hp
  refine ⟨hp',hl,?_⟩
  unfold remainderDist at he
  omega

noncomputable def errorTerm (h n p : ℕ) :=
  envelope (h^2) (xPhase n p) * (Real.log p / p)

theorem total_boundary (n P h : ℕ) (hn : 0 < n) (hP : 0 < P) (hh : 0 < h) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ P ≤ p ∧ p ≤ n) :
    ∑ p ∈ s, errorTerm h n p ≤ Real.log n / P + Real.log (2*n:ℕ) * (harmonic n:ℝ) / (2*h) := by
  let S := fun r => s.filter (fun p => remainderDist n p = r)
  have hs' (r p : ℕ) (hp : p ∈ S r) := mem_filter.mp hp
  have hfiber (r : ℕ) : ∑ p ∈ S (r+1), errorTerm h n p ≤
      Real.log (2*n:ℕ) / (2*h) * (((r+1:ℕ):ℝ)⁻¹) := by
    by_cases hlt : r+1 < n
    · let c : ℝ := 4*(h:ℝ)*(r+1:ℕ)
      have hc : 0 < c := by dsimp [c]; positivity
      have hlogs := fiber_logs n (r+1) hlt (S (r+1))
        (fun p hp => ⟨(hs p (hs' _ _ hp).1).1,(hs' _ _ hp).2⟩)
      calc
        _ ≤ ∑ p ∈ S (r+1), Real.log p / c := by
          apply sum_le_sum
          intro p hp
          have hprime := (hs p (hs' _ _ hp).1).1
          have hp' : (0:ℝ)<p := by exact_mod_cast hprime.pos
          have hb := envelope_off_boundary h n p hprime.pos
          rw [(hs' _ _ hp).2] at hb
          change c * envelope (h^2) (xPhase n p) ≤ p at hb
          unfold errorTerm
          apply (le_div_iff₀ hc).mpr
          calc
            _ = (c*envelope (h^2) (xPhase n p))*(Real.log p / p) := by ring
            _ ≤ (p:ℝ)*(Real.log p / p) := mul_le_mul_of_nonneg_right hb (by positivity)
            _ = Real.log p := by field_simp
        _ = (∑ p ∈ S (r+1), Real.log p) / c := (sum_div ..).symm
        _ ≤ (2*Real.log (2*n:ℕ))/c := div_le_div_of_nonneg_right hlogs hc.le
        _ = _ := by dsimp [c]; push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    · have he : S (r+1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hle := (hs p (hs' _ _ hp).1).2.2
        have hm := Nat.mod_lt n (hs p (hs' _ _ hp).1).1.pos
        have hd : remainderDist n p ≤ n%p := min_le_left ..
        have heq := (hs' _ _ hp).2
        omega
      rw [he, sum_empty]; positivity
  have hzero : ∑ p ∈ S 0, errorTerm h n p ≤ Real.log n / P := by
    apply le_trans _ (fiber_zero n P hn hP (S 0)
      (fun p hp => ⟨(hs p (hs' _ _ hp).1).1,(hs p (hs' _ _ hp).1).2.1,(hs' _ _ hp).2⟩))
    apply sum_le_sum
    intro p _
    have hcos := Real.cos_sq_le_one (phase (xPhase n p))
    have he : envelope (h^2) (xPhase n p) ≤ 1 := pow_le_one₀ (sq_nonneg _) hcos
    exact (mul_le_mul_of_nonneg_right he (show 0 ≤ Real.log p / p by positivity)).trans_eq (one_mul _)
  have hm : ∀ p ∈ s, remainderDist n p ∈ range (n+1) := by
    intro p hp
    have := min_le_left (n%p) (p-n%p)
    have := Nat.mod_le n p
    unfold remainderDist; simp only [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hm (errorTerm h n), sum_range_succ']
  change (∑ r ∈ range n, ∑ p ∈ S (r+1), errorTerm h n p) + (∑ p ∈ S 0, errorTerm h n p) ≤ _
  have hsum := sum_le_sum (s := range n) (fun r _ => hfiber r)
  rw [← mul_sum] at hsum
  have harr : (∑ r ∈ range n, (((r+1:ℕ):ℝ)⁻¹)) = (harmonic n:ℝ) := by simp [harmonic]
  rw [harr] at hsum
  linarith [show Real.log (2*n:ℕ)/(2*h)*(harmonic n:ℝ) =
    Real.log (2*n:ℕ)*(harmonic n:ℝ)/(2*h) by ring]

#print axioms total_boundary
end AsalSecim.HalfApprox


namespace AsalSecim.HalfApprox
open Finset Filter
open scoped Topology

noncomputable def logSize (n : ℕ) := 1+Real.log (2*n:ℕ)
noncomputable def smoothingOrder (n : ℕ) := ⌈logSize n ^ 3⌉₊ + 1

theorem window_boundary (n L R h : ℕ) (hn : 0 < n) (hR : R ≤ n) (hh : 0 < h) :
    weightedWindow n L R (fun p => envelope (h^2) (xPhase n p)) ≤
      Real.log n / (L+1:ℕ) + Real.log (2*n:ℕ) * (harmonic n:ℝ) / (2*h) := by
  let s := (Ico (L+1) (R+1)).filter Nat.Prime
  have he := total_boundary n (L+1) h hn (by omega) hh s (by
    intro p hp
    obtain ⟨hlt,hpr⟩ := mem_filter.mp hp
    exact ⟨hpr,(mem_Ico.mp hlt).1,by have := (mem_Ico.mp hlt).2; omega⟩)
  change (∑ p ∈ (Ico (L+1) (R+1)).filter Nat.Prime, errorTerm h n p) ≤ _ at he
  rw [sum_filter, sum_Ico_eq_sum_range] at he
  simpa [weightedWindow, errorTerm, logPrimeWeight, Nat.add_sub_add_right, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using he

theorem boundary_vanishes (t : ℝ) (ht : 1<t) :
    Tendsto (fun n => weightedWindow n (baseCut n t) (sliceEnd n)
      (fun p => envelope (smoothingOrder n^2) (xPhase n p))) atTop (𝓝 0) := by
  have hnlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => Real.log n / scale n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp hnlim
  have h2 : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)) atTop atTop := by
    simpa using hnlim.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hlog : Tendsto logSize atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h2)
  have hz := ha.add (tendsto_inv_atTop_zero.comp hlog)
  apply squeeze_zero' _ _ (by simpa using hz)
  · filter_upwards with n
    unfold weightedWindow
    apply sum_nonneg
    intro i _
    split
    · unfold envelope logPrimeWeight; positivity
    · exact le_rfl
  · filter_upwards [slice_geometry 0 (by norm_num) (by norm_num), eventually_ge_atTop (1:ℕ)] with n hg hn
    apply (window_boundary n _ _ _ (by omega) hg.2.2.1 (Nat.zero_lt_succ _)).trans
    apply add_le_add
    · have hsc : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
      have hfl := Nat.lt_floor_add_one (t*scale n)
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hsc (by
        unfold baseCut; push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) hsc.le])
    · let z := logSize n
      have hlg : 0 ≤ Real.log (2*n:ℕ) := Real.log_natCast_nonneg _
      have hz1 : 1 ≤ z := by dsimp [z,logSize]; linarith
      have hzpos : 0 < z := by linarith
      have hp : 0 < (smoothingOrder n:ℝ) := by unfold smoothingOrder; positivity
      have ho : z^3 ≤ (smoothingOrder n:ℝ) := by
        unfold smoothingOrder; push_cast
        linarith [Nat.le_ceil (z^3)]
      have hh : (harmonic n:ℝ) ≤ z := (harmonic_le_one_add_log n).trans (by
        unfold z logSize
        exact add_le_add_right (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
          (by exact_mod_cast (show n ≤ 2*n by omega))) _)
      have hl : Real.log (2*n:ℕ) ≤ z := by dsimp [z,logSize]; linarith
      have hhar : (0:ℝ) ≤ (harmonic n:ℝ) := by
        unfold harmonic; push_cast; positivity
      have hb := mul_le_mul hl hh hhar hzpos.le
      change Real.log (2*n:ℕ)*(harmonic n:ℝ)/(2*smoothingOrder n) ≤ z⁻¹
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hzpos]
      nlinarith [mul_le_mul_of_nonneg_right hb hzpos.le]

/-- The entire smoothing error is unconditional. Only the signed smooth prime sum remains below. -/
theorem low_from_one_smooth_sum
    (main : ∀ t : ℝ, 1<t → Tendsto (fun n => weightedWindow n (baseCut n t) (sliceEnd n)
      (signedApprox (smoothingOrder n ^ 2) n)) atTop (𝓝 0)) : LowPrimeEstimate paperK :=
  low_from_smooth _ main boundary_vanishes

#print axioms boundary_vanishes
#print axioms low_from_one_smooth_sum
end AsalSecim.HalfApprox


namespace AsalSecim.HalfApprox
open Finset

theorem approx_reflect (m : ℕ) (u : ℝ) : approxHalf m (-u) + approxHalf m u = 1 := by
  let a := (1+u)/2
  let b := (1-u)/2
  have hab : a+b=1 := by dsimp [a,b]; ring
  change (∑ j ∈ range (2*m+1), vote m j * weight m j ((1 + -u)/2) ((1 - -u)/2)) +
    (∑ j ∈ range (2*m+1), vote m j * weight m j a b)=1
  rw [show (1 + -u)/2=b by dsimp [b]; ring, show (1 - -u)/2=a by dsimp [a]; ring,
    ← sum_range_reflect (fun j => vote m j * weight m j b a), ← sum_add_distrib]
  calc
    _ = ∑ j ∈ range (2*m+1), weight m j a b := by
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ 2*m := by simpa using hj
      have hs : weight m (2*m-j) b a = weight m j a b := by
        unfold weight
        rw [show 2*m-(2*m-j)=j by omega, Nat.choose_symm hj']; ring
      have hv : vote m (2*m-j)+vote m j = 1 := by
        unfold vote
        split_ifs <;> norm_num <;> omega
      simp only [Nat.add_sub_cancel, hs, ← add_mul, hv, one_mul]
    _ = 1 := by simp only [weight, ← add_pow, hab, one_pow]

theorem sine_phase (x : ℝ) : Real.sin (phase x) = Real.sin (2*Real.pi*x) := by
  have he : phase x = 2*Real.pi*x - (⌊x⌋:ℝ)*(2*Real.pi) := by unfold phase Int.fract; ring
  rw [he, Real.sin_sub_int_mul_two_pi]

theorem smooth_half_period (m : ℕ) (x : ℝ) : smooth m (x+1/2) + smooth m x = 1 := by
  unfold smooth
  rw [sine_phase, sine_phase, show 2*Real.pi*(x+1/2) = 2*Real.pi*x+Real.pi by ring,
    Real.sin_add_pi, approx_reflect]

#print axioms smooth_half_period
end AsalSecim.HalfApprox

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction
noncomputable section

def cut (D : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ D then f k else 0, by simp⟩

def rest (D : ℕ) (f : ArithmeticFunction ℝ) := f - cut D f

def smallMu (U : ℕ) := cut U (moebius : ArithmeticFunction ℝ)
def largeMu (U : ℕ) := rest U (moebius : ArithmeticFunction ℝ)
def smallLambda (V : ℕ) := cut V vonMangoldt
def smallCoeff (U V : ℕ) := smallMu U * smallLambda V
def largeCoeff (V : ℕ) := (zeta : ArithmeticFunction ℝ) * rest V vonMangoldt

theorem vaughan (U V : ℕ) :
    vonMangoldt = smallLambda V + smallMu U * ArithmeticFunction.log -
      smallCoeff U V * (zeta : ArithmeticFunction ℝ) + largeMu U * largeCoeff V := by
  let μR : ArithmeticFunction ℝ := moebius
  let ζR : ArithmeticFunction ℝ := zeta
  have hinv : μR*ζR=1 := coe_moebius_mul_coe_zeta
  have hlog : ζR*vonMangoldt = ArithmeticFunction.log := zeta_mul_vonMangoldt
  change vonMangoldt = smallLambda V + smallMu U * ArithmeticFunction.log -
    (smallMu U * smallLambda V) * ζR + (μR-smallMu U) * (ζR*(vonMangoldt-smallLambda V))
  rw [← hlog]
  linear_combination (norm := ring) (smallLambda V-vonMangoldt) * hinv

theorem smallCoeff_support (U V k : ℕ) (hk : U*V < k) : smallCoeff U V k=0 := by
  unfold smallCoeff
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro q hq
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hq).1
  change (if q.1 ≤ U then _ else 0)*(if q.2 ≤ V then _ else 0)=0
  by_cases h₁ : q.1 ≤ U
  · have h₂ : ¬ q.2 ≤ V := fun h => (Nat.not_lt_of_ge (hprod ▸ Nat.mul_le_mul h₁ h)) hk
    simp [h₂]
  · simp [h₁]

theorem truncated_abs (U d : ℕ) : |smallMu U d| ≤ 1 := by
  change |if d ≤ U then ((moebius d:ℤ):ℝ) else 0| ≤ 1
  split
  · exact_mod_cast (abs_moebius_le_one (n:=d))
  · norm_num

theorem largeMu_control (U d : ℕ) : |largeMu U d| ≤ 1 ∧ (d ≤ U → largeMu U d = 0) := by
  change |((moebius d:ℤ):ℝ)-(if d ≤ U then ((moebius d:ℤ):ℝ) else 0)| ≤ 1 ∧ _
  by_cases h : d ≤ U
  · constructor
    · simp [h]
    · intro _; change ((moebius d:ℤ):ℝ) - (if d≤U then _ else 0)=0; simp [h]
  · simp [h]; exact_mod_cast (abs_moebius_le_one (n:=d))

theorem smallCoeff_bound (U V k : ℕ) : |smallCoeff U V k| ≤ Real.log k := by
  unfold smallCoeff
  rw [ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ q ∈ k.divisorsAntidiagonal, vonMangoldt q.2 := by
      apply sum_le_sum
      intro q _
      rw [abs_mul]
      have hv : |smallLambda V q.2| ≤ vonMangoldt q.2 := by
        change |if q.2 ≤ V then _ else 0| ≤ _
        split <;> simp [abs_of_nonneg vonMangoldt_nonneg, vonMangoldt_nonneg]
      simpa using mul_le_mul (truncated_abs U q.1) hv (abs_nonneg _) zero_le_one
    _ = Real.log k := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ y => vonMangoldt y), vonMangoldt_sum]

theorem largeCoeff_control (V k : ℕ) : 0 ≤ largeCoeff V k ∧
    largeCoeff V k ≤ Real.log k ∧ (k ≤ V → largeCoeff V k = 0) := by
  unfold largeCoeff
  rw [coe_zeta_mul_apply]
  have he (d : ℕ) : rest V vonMangoldt d = if d ≤ V then 0 else vonMangoldt d := by
    change vonMangoldt d - (if d ≤ V then _ else 0) = _
    split <;> simp
  simp_rw [he]
  constructor
  · apply sum_nonneg; intro i _; split <;> simp [vonMangoldt_nonneg]
  constructor
  · rw [← vonMangoldt_sum]
    apply sum_le_sum; intro i _; split <;> simp [vonMangoldt_nonneg]
  · intro hk
    apply sum_eq_zero
    intro i hi
    simp [((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hi)) (Nat.dvd_of_mem_divisors hi)).trans hk)]

#print axioms vaughan
#print axioms smallCoeff_support
#print axioms smallCoeff_bound
#print axioms largeCoeff_control
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Filter Finset ArithmeticFunction HalfApprox
open scoped Topology BigOperators
noncomputable section

def seriesWindow (a : ArithmeticFunction ℝ) (L R : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (R-L), f (L+i+1) * (a (L+i+1) / (L+i+1:ℕ))

def nonprimeTailTerm (d : ℕ) : ℝ := (if d.Prime then 0 else vonMangoldt d) / d

theorem summable_tailTerm : Summable nonprimeTailTerm := by
  apply (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr
  intro d
  have hm : (d : ZMod 1) = 0 := Subsingleton.elim ..
  simp [nonprimeTailTerm, vonMangoldt.residueClass, Set.indicator,hm]

theorem approx_between (m : ℕ) (x : ℝ) : 0 ≤ smooth m x ∧ smooth m x ≤ 1 := by
  let u := Real.sin (phase x)
  let a := (1+u)/2
  let b := (1-u)/2
  have ha : 0 ≤ a := by dsimp [a,u]; linarith [Real.neg_one_le_sin (phase x)]
  have hb : 0 ≤ b := by dsimp [b,u]; linarith [Real.sin_le_one (phase x)]
  have hab : a+b=1 := by dsimp [a,b]; ring
  have hw (j : ℕ) : 0 ≤ HalfApprox.weight m j a b := by unfold HalfApprox.weight; positivity
  have hv (j : ℕ) : 0 ≤ vote m j ∧ vote m j ≤ 1 := by unfold vote; split_ifs <;> norm_num
  change 0 ≤ ∑ j ∈ range (2*m+1), vote m j * HalfApprox.weight m j a b ∧ _
  constructor
  · exact sum_nonneg (fun j _ => mul_nonneg (hv j).1 (hw j))
  · calc
      smooth m x ≤ ∑ j ∈ range (2*m+1), HalfApprox.weight m j a b :=
        sum_le_sum (s := range (2*m+1)) (fun j _ => mul_le_of_le_one_left (hw j) (hv j).2)
      _ = 1 := by simp only [HalfApprox.weight, ← add_pow, hab, one_pow]

theorem signed_bound (m n p : ℕ) : |signedApprox m n p| ≤ 1/2 := by
  have hb := approx_between m (xPhase n p)
  have hs : |smooth m (xPhase n p)-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  unfold signedApprox
  rw [abs_mul]
  have hbit : |1-2*bit (yPhase n p)|=1 := by unfold bit; split <;> norm_num
  rwa [hbit,mul_one]

theorem tails_vanish (L R : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => ∑ i ∈ range (R n-L n), nonprimeTailTerm (L n+i+1)) atTop (𝓝 0) := by
  have hstart : Tendsto (fun n => L n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) hL
  have hend : Tendsto (fun n => L n+1+(R n-L n)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hstart
  have h := summable_tailTerm.hasSum.tendsto_sum_nat
  have hh := (h.comp hend).sub (h.comp hstart)
  rw [sub_self] at hh
  apply hh.congr
  intro n
  change (∑ i ∈ range (L n+1+(R n-L n)), nonprimeTailTerm i) - (∑ i ∈ range (L n+1), nonprimeTailTerm i) = _
  rw [sum_range_add,add_sub_cancel_left]
  apply sum_congr rfl; intro i _; congr 1; omega

theorem prime_to_vonMangoldt (L R : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hf : ∀ n d, |f n d| ≤ 1) :
    Tendsto (fun n => weightedWindow n (L n) (R n) (f n) -
      seriesWindow vonMangoldt (L n) (R n) (f n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tails_vanish L R hL)
  filter_upwards with n
  rw [Real.norm_eq_abs]
  unfold weightedWindow seriesWindow
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  let d := L n+i+1
  change |(if d.Prime then f n d*logPrimeWeight d else 0) - f n d*(vonMangoldt d/d)| ≤ nonprimeTailTerm d
  by_cases hp : d.Prime
  · simp [hp,nonprimeTailTerm,logPrimeWeight,vonMangoldt_apply_prime hp]
  · have hw : 0 ≤ vonMangoldt d/(d:ℝ) := div_nonneg vonMangoldt_nonneg (by positivity)
    simpa [hp,nonprimeTailTerm,abs_mul,abs_of_nonneg hw] using mul_le_of_le_one_left hw (hf n d)

theorem split_window (U V L R : ℕ) (hv : V ≤ L) (f : ℕ → ℝ) :
    seriesWindow vonMangoldt L R f =
      seriesWindow (smallMu U * ArithmeticFunction.log) L R f -
      seriesWindow (smallCoeff U V * (zeta : ArithmeticFunction ℝ)) L R f +
      seriesWindow (largeMu U * largeCoeff V) L R f := by
  unfold seriesWindow
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let d := L+i+1
  have he := congrArg (fun g : ArithmeticFunction ℝ => g d) (vaughan U V)
  have hsmall : smallLambda V d = 0 := by
    change (if d ≤ V then _ else 0) = 0
    rw [if_neg (by dsimp [d]; omega)]
  change vonMangoldt d = smallLambda V d + _ - _ + _ at he
  change vonMangoldt d = smallLambda V d + (smallMu U * ArithmeticFunction.log) d -
    (smallCoeff U V * (zeta : ArithmeticFunction ℝ)) d + (largeMu U * largeCoeff V) d at he
  rw [hsmall,zero_add] at he
  change f d * (vonMangoldt d / d) = _
  rw [he]
  dsimp [d]
  ring

def targetWeight (n : ℕ) := signedApprox (smoothingOrder n^2) n

theorem low_from_vaughan (U V : ℕ → ℕ)
    (hV : ∀ t : ℝ, 1<t → ∀ᶠ n in atTop, V n ≤ baseCut n t)
    (h1 : ∀ t : ℝ, 1<t → Tendsto (fun n => seriesWindow (smallMu (U n) * ArithmeticFunction.log)
      (baseCut n t) (sliceEnd n) (targetWeight n)) atTop (𝓝 0))
    (h2 : ∀ t : ℝ, 1<t → Tendsto (fun n => seriesWindow (smallCoeff (U n) (V n) * (zeta : ArithmeticFunction ℝ))
      (baseCut n t) (sliceEnd n) (targetWeight n)) atTop (𝓝 0))
    (h3 : ∀ t : ℝ, 1<t → Tendsto (fun n => seriesWindow (largeMu (U n) * largeCoeff (V n))
      (baseCut n t) (sliceEnd n) (targetWeight n)) atTop (𝓝 0)) :
    LowPrimeEstimate paperK := by
  apply low_from_one_smooth_sum
  intro t ht
  have hL : Tendsto (fun n => baseCut n t) atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)).const_mul_atTop (by linarith)
  have hd := prime_to_vonMangoldt _ sliceEnd targetWeight hL (fun n d => (signed_bound _ n d).trans (by norm_num))
  have ha := ((h1 t ht).sub (h2 t ht)).add (h3 t ht)
  have hm : Tendsto (fun n => seriesWindow vonMangoldt (baseCut n t) (sliceEnd n) (targetWeight n))
      atTop (𝓝 0) := by
    simp only [sub_zero, add_zero] at ha
    apply ha.congr'
    filter_upwards [hV t ht] with n hn
    exact (split_window _ _ _ _ hn _).symm
  simpa [targetWeight] using hd.add hm

#print axioms prime_to_vonMangoldt
#print axioms split_window
#print axioms low_from_vaughan
end
end AsalSecim.PrimeSums

namespace AsalSecim.Bands
open Finset Submodule AddCircle HalfApprox MeasureTheory
open scoped BigOperators
noncomputable section

def indices (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
def mode (k : ℤ) (x : ℝ) : ℂ := AddCircle.fourier k (x : AddCircle (1:ℝ))
def band (m : ℕ) := Submodule.span ℂ (mode '' (indices m : Set ℤ))

theorem mode_mem {k : ℤ} {m : ℕ} (hk : k ∈ indices m) : mode k ∈ band m :=
  subset_span ⟨k,hk,rfl⟩

theorem const_mem (m : ℕ) (c : ℂ) : (fun _ : ℝ => c) ∈ band m := by
  have h := (band m).smul_mem c (mode_mem (k:=0) (m:=m) (by simp [indices]))
  convert h using 1
  ext x; simp [mode, AddCircle.fourier_zero']

theorem mode_product (k l : ℤ) : mode k * mode l = mode (k+l) := by
  ext x; exact AddCircle.fourier_add.symm

theorem band_mul {a b : ℕ} {f g : ℝ → ℂ} (hf : f ∈ band a) (hg : g ∈ band b) :
    f*g ∈ band (a+b) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,hk,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨l,hl,rfl⟩ := hg
      rw [mode_product]
      apply mode_mem
      have hk' := mem_Icc.mp (show k ∈ indices a from hk)
      have hl' := mem_Icc.mp (show l ∈ indices b from hl)
      unfold indices; rw [mem_Icc]; push_cast; omega
    | zero => simp
    | add f g _ _ h₁ h₂ => rw [mul_add]; exact (band _).add_mem h₁ h₂
    | smul c f _ h => rw [mul_smul_comm]; exact (band _).smul_mem c h
  | zero => simp
  | add f g _ _ h₁ h₂ => rw [add_mul]; exact (band _).add_mem h₁ h₂
  | smul c f _ h => rw [smul_mul_assoc]; exact (band _).smul_mem c h

theorem band_pow {f : ℝ → ℂ} (hf : f ∈ band 1) (j : ℕ) : f^j ∈ band j := by
  induction j with
  | zero => exact (pow_zero f) ▸ const_mem 0 1
  | succ j ih => rw [pow_succ]; exact band_mul ih hf

def sine (x : ℝ) : ℂ := Real.sin (2*Real.pi*x)
theorem sine_mem : sine ∈ band 1 := by
  have h₁ := mode_mem (m:=1) (k:=1) (by decide)
  have h₂ := mode_mem (m:=1) (k:= -1) (by decide)
  have he : sine = (-Complex.I/2) • (mode 1-mode (-1)) := by
    funext x
    let a := 2*Real.pi*x
    have h₁x : mode 1 x = Complex.exp ((a:ℂ)*Complex.I) := by
      rw [mode,AddCircle.fourier_coe_apply]; dsimp [a]; push_cast; ring_nf
    have h₂x : mode (-1) x = Complex.exp ((-(a:ℂ))*Complex.I) := by
      rw [mode,AddCircle.fourier_coe_apply]; dsimp [a]; push_cast; ring_nf
    change ((Real.sin a):ℂ) = (-Complex.I/2)*(mode 1 x-mode (-1) x)
    rw [h₁x,h₂x, Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    linear_combination (norm := ring) Complex.sin (a:ℂ) * Complex.I_mul_I
  rw [he]
  exact (band 1).smul_mem _ ((band 1).sub_mem h₁ h₂)

theorem smooth_mem (m : ℕ) : (fun x => (smooth m x:ℂ)) ∈ band (2*m) := by
  let a : ℝ → ℂ := fun x => (1+sine x)/2
  let b : ℝ → ℂ := fun x => (1-sine x)/2
  have ha : a ∈ band 1 := by
    convert (band 1).smul_mem (1/2:ℂ) ((band 1).add_mem (const_mem 1 1) sine_mem) using 1
    funext x; change (1+sine x)/2=(1/2:ℂ)*(1+sine x); ring
  have hb : b ∈ band 1 := by
    convert (band 1).smul_mem (1/2:ℂ) ((band 1).sub_mem (const_mem 1 1) sine_mem) using 1
    funext x; change (1-sine x)/2=(1/2:ℂ)*(1-sine x); ring
  let term := fun j : ℕ => ((vote m j:ℂ)*((2*m).choose j:ℂ)) • (a^j*b^(2*m-j))
  have ht (j : ℕ) (hj : j ∈ range (2*m+1)) : term j ∈ band (2*m) := by
    have hj' : j ≤ 2*m := by simpa using hj
    have hh := band_mul (band_pow ha j) (band_pow hb (2*m-j))
    rw [Nat.add_sub_of_le hj'] at hh
    exact (band _).smul_mem _ hh
  have he : (fun x => (smooth m x:ℂ)) = ∑ j ∈ range (2*m+1), term j := by
    funext x
    simp only [smooth,approxHalf,sine_phase,Complex.ofReal_sum,Finset.sum_apply]
    apply sum_congr rfl; intro j _
    dsimp [term,HalfApprox.weight,a,b,sine]; push_cast; ring
  rw [he]; exact (band _).sum_mem ht

def liftSeries (m : ℕ) (c : ℤ → ℂ) : AddCircle (1:ℝ) → ℂ :=
  ∑ k ∈ indices m, c k • (AddCircle.fourier k : AddCircle (1:ℝ) → ℂ)

theorem lift_coeff (m : ℕ) (c : ℤ → ℂ) (j : ℤ) (hj : j ∈ indices m) :
    AddCircle.fourierCoeff (liftSeries m c) j = c j := by
  unfold liftSeries
  rw [AddCircle.fourierCoeff_sum]
  · simp only [Finset.sum_apply,AddCircle.fourierCoeff_const_smul,AddCircle.fourierCoeff_fourier]
    simp [Pi.single_apply, hj, smul_eq_mul]
  · intro k _
    exact ((AddCircle.fourier k).continuous.const_smul (c k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem smooth_coefficients (m : ℕ) : ∃ c : ℤ → ℂ,
    (∀ k ∈ indices (2*m), ‖c k‖ ≤ 1) ∧
    ∀ x : ℝ, (smooth m x:ℂ) = ∑ k ∈ indices (2*m), c k*mode k x := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp (smooth_mem m)
  have he (x : ℝ) : (smooth m x:ℂ) = ∑ k ∈ indices (2*m), c k * mode k x := by
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc.symm x
  have hsup (x : AddCircle (1:ℝ)) : ‖liftSeries (2*m) c x‖ ≤ 1 := by
    induction x using QuotientAddGroup.induction_on with | _ x =>
      have hval : liftSeries (2*m) c x = (smooth m x:ℂ) := by
        simp only [liftSeries,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]; exact (he x).symm
      rw [hval,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (PrimeSums.approx_between m x).1]
      exact (PrimeSums.approx_between m x).2
  refine ⟨c,fun k hk => ?_,he⟩
  rw [← lift_coeff (2*m) c k hk, AddCircle.fourierCoeff]
  apply (norm_integral_le_of_norm_le_const (C:=1) (ae_of_all _ (fun x => ?_))).trans
  · simp
  · rw [norm_smul,AddCircle.fourier_apply,Circle.norm_coe,one_mul]; exact hsup x

#print axioms smooth_coefficients
end
end AsalSecim.Bands

namespace AsalSecim.Bands
open Finset HalfApprox PrimeSums ArithmeticFunction Filter
open scoped Topology
noncomputable section

theorem mode_add_x (k : ℤ) (x y : ℝ) : mode k (x+y)=mode k x * mode k y := by
  unfold mode
  rw [AddCircle.fourier_coe_apply,AddCircle.fourier_coe_apply,AddCircle.fourier_coe_apply,← Complex.exp_add]
  push_cast; ring_nf

theorem centered_coefficients (m : ℕ) : ∃ c : ℤ → ℂ,
    (∀ k ∈ (indices (2*m)).erase 0, ‖c k‖ ≤ 1) ∧
    ∀ x, ((smooth m x-1/2:ℝ):ℂ) = ∑ k ∈ (indices (2*m)).erase 0, c k*mode k x := by
  obtain ⟨a,ha,h⟩ := smooth_coefficients m
  let c := fun k => a k * (1-mode k (1/2))/2
  have hzero : c 0=0 := by simp [c,mode,AddCircle.fourier_zero']
  refine ⟨c,fun k hk => ?_,fun x => ?_⟩
  · have hnorm : ‖mode k (1/2)‖=1 := Circle.norm_coe _
    have hh := norm_sub_le (1:ℂ) (mode k (1/2))
    rw [norm_one,hnorm] at hh
    dsimp [c]; rw [norm_div,norm_mul]; norm_num
    nlinarith [mul_le_mul (ha _ (mem_of_mem_erase hk)) hh (norm_nonneg _) zero_le_one]
  · have hsum : ∑ k ∈ (indices (2*m)).erase 0, c k*mode k x =
        ∑ k ∈ indices (2*m), c k*mode k x := by
      have h0 : (0:ℤ) ∈ indices (2*m) := by simp [indices]
      simpa only [hzero,zero_mul,add_zero] using sum_erase_add (indices (2*m)) (fun k => c k*mode k x) h0
    rw [hsum]
    have hh : ((smooth m x-1/2:ℝ):ℂ)=((smooth m x:ℂ)-(smooth m (x+1/2):ℂ))/2 := by
      have hh' := smooth_half_period m x
      have hreal : smooth m x - 1/2=(smooth m x-smooth m (x+1/2))/2 := by linarith
      exact_mod_cast hreal
    rw [hh,h x,h (x+1/2), ← sum_sub_distrib, Finset.sum_div]
    apply sum_congr rfl
    intro k _
    rw [mode_add_x]; dsimp [c]; ring

def modeWindow (n L R : ℕ) (k : ℤ) : ℂ :=
  ∑ i ∈ range (R-L), let d := L+i+1
    mode k (xPhase n d) * ((1-2*bit (yPhase n d))*(vonMangoldt d/d):ℝ)

theorem signed_mode_bound (m n L R : ℕ) (E : ℝ) (hE : 0≤E)
    (hw : ∀ k ∈ (indices (2*m)).erase 0, ‖modeWindow n L R k‖ ≤ E) :
    |seriesWindow vonMangoldt L R (signedApprox m n)| ≤ (4*(m:ℝ)+1)*E := by
  obtain ⟨c,hc,hexp⟩ := centered_coefficients m
  let s := (indices (2*m)).erase 0
  have he : ((seriesWindow vonMangoldt L R (signedApprox m n)):ℂ) =
      ∑ k ∈ s, c k * modeWindow n L R k := by
    unfold seriesWindow modeWindow
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,signedApprox]
    simp_rw [hexp, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro i _
    push_cast; ring
  have hz := congrArg (fun w : ℂ => ‖w‖) he
  rw [Complex.norm_real,Real.norm_eq_abs] at hz
  rw [hz]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ k ∈ s, E := by
      apply sum_le_sum; intro k hk; rw [norm_mul]
      simpa using mul_le_mul (hc _ hk) (hw _ hk) (norm_nonneg _) zero_le_one
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      have hle := card_le_card (erase_subset (0:ℤ) (indices (2*m)))
      have hcard : (indices (2*m)).card=4*m+1 := by
        rw [indices,Int.card_Icc]; omega
      rw [hcard] at hle
      exact_mod_cast hle

theorem low_from_nonzero_modes (E : ℝ → ℕ → ℝ)
    (herr : ∀ t:ℝ, 1<t → Tendsto (fun n => (4*((smoothingOrder n^2:ℕ):ℝ)+1)*E t n) atTop (𝓝 0))
    (hpos : ∀ t:ℝ, 1<t → ∀ᶠ n in atTop, 0≤E t n)
    (hmode : ∀ t:ℝ, 1<t → ∀ᶠ n in atTop, ∀ k ∈ (indices (2*smoothingOrder n^2)).erase 0,
      ‖modeWindow n (baseCut n t) (sliceEnd n) k‖ ≤ E t n) : LowPrimeEstimate paperK := by
  apply low_from_one_smooth_sum
  intro t ht
  have hL : Tendsto (fun n => baseCut n t) atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)).const_mul_atTop (by linarith)
  have hd := prime_to_vonMangoldt _ sliceEnd targetWeight hL (fun n d => (signed_bound _ n d).trans (by norm_num))
  have hm : Tendsto (fun n => seriesWindow vonMangoldt (baseCut n t) (sliceEnd n) (targetWeight n))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (herr t ht)
    filter_upwards [hpos t ht,hmode t ht] with n hn hw
    rw [Real.norm_eq_abs]
    exact signed_mode_bound _ _ _ _ _ hn hw
  simpa [targetWeight] using hd.add hm

#print axioms centered_coefficients
#print axioms low_from_nonzero_modes
end
end AsalSecim.Bands

namespace AsalSecim.PhaseSum
open Finset
noncomputable section

def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*x:ℝ):ℂ))

theorem wave_add (x y : ℝ) : wave (x+y)=wave x*wave y := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem wave_norm (x : ℝ) : ‖wave x‖=1 := by
  unfold wave
  rw [mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem chord (t : ℝ) : ‖wave t-1‖ = 2*|Real.sin (Real.pi*t)| := by
  unfold wave
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [show 2*Real.pi*t/2=Real.pi*t by ring]

theorem chord_lower {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1/2) : 4*t ≤ ‖wave t-1‖ := by
  rw [chord]
  have h := Real.mul_le_sin (x:=Real.pi*t) (by positivity) (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h₁)])
  have he : (2/Real.pi)*(Real.pi*t)=2*t := by field_simp
  rw [he] at h
  linarith [le_abs_self (Real.sin (Real.pi*t))]

theorem chord_upper (x y : ℝ) : ‖wave x-wave y‖ ≤ 2*Real.pi*|x-y| := by
  have he : wave x-wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul, ← wave_add, sub_add_cancel,one_mul]
  rw [he,norm_mul,wave_norm,mul_one,chord]
  have hs := Real.abs_sin_le_abs (x:=Real.pi*(x-y))
  rw [abs_mul,abs_of_nonneg Real.pi_pos.le] at hs
  linarith

theorem inverse_step {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a⁻¹-b⁻¹‖ = ‖b-a‖/(‖a‖*‖b‖) := by
  rw [show a⁻¹-b⁻¹=(b-a)/(a*b) by field_simp, norm_div, norm_mul]

/-- A finite first-difference estimate, valid uniformly in the length of the sum.
The decreasing increments are measured in turns. Endpoints are included. -/
theorem monotone_increment (f d : ℕ → ℝ) (N : ℕ) (rho : ℝ) (hrho : 0 < rho)
    (hf : ∀ j < N, f (j+1)=f j+d j)
    (hm : ∀ j < N, d (j+1) ≤ d j)
    (hd : ∀ j ≤ N, rho ≤ d j ∧ d j ≤ 1/2) :
    ‖∑ j ∈ range N, wave (f j)‖ ≤ 2/(4*rho) + (2*Real.pi)/(4*rho)^2 * (d 0-d N) := by
  let z := fun j => wave (f j)
  let a := fun j => wave (d j)-1
  let u := fun j => (a j)⁻¹
  have ha (j : ℕ) (hj : j ≤ N) : 4*rho ≤ ‖a j‖ :=
    (by linarith [(hd j hj).1] : 4*rho ≤ 4*d j).trans (chord_lower (hrho.le.trans (hd j hj).1) (hd j hj).2)
  have hne (j : ℕ) (hj : j ≤ N) : a j ≠ 0 := by
    have hh := ha j hj
    intro he; rw [he,norm_zero] at hh; linarith
  have hu (j : ℕ) (hj : j ≤ N) : ‖u j‖ ≤ 1/(4*rho) := by
    rw [show ‖u j‖=‖a j‖⁻¹ by simp [u],inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (ha j hj)
  have hstep (j : ℕ) (hj : j < N) :
      z j = (z (j+1)*u (j+1)-z j*u j) - z (j+1)*(u (j+1)-u j) := by
    have hz : z (j+1)=z j*wave (d j) := by dsimp [z]; rw [hf j hj,wave_add]
    rw [hz]
    calc
      _ = z j*(a j*(a j)⁻¹) := by rw [mul_inv_cancel₀ (hne j hj.le), mul_one]
      _ = _ := by dsimp [u,a]; ring
  have hv (j : ℕ) (hj : j < N) :
      ‖z (j+1)*(u (j+1)-u j)‖ ≤ (2*Real.pi)/(4*rho)^2 * (d j-d (j+1)) := by
    rw [norm_mul,wave_norm,one_mul,show ‖u (j+1)-u j‖=‖a j-a (j+1)‖/(‖a (j+1)‖*‖a j‖)
      from inverse_step (hne _ hj) (hne _ hj.le)]
    have he : a j-a (j+1)=wave (d j)-wave (d (j+1)) := by dsimp [a]; ring
    rw [he]
    have htop := chord_upper (d j) (d (j+1))
    rw [abs_of_nonneg (sub_nonneg.mpr (hm j hj))] at htop
    have hden : (4*rho)^2 ≤ ‖a (j+1)‖*‖a j‖ := by
      rw [pow_two]; exact mul_le_mul (ha _ hj) (ha _ hj.le) (by positivity) (norm_nonneg _)
    calc
      _ ≤ (2*Real.pi*(d j-d (j+1)))/(4*rho)^2 :=
        div_le_div₀ ((norm_nonneg _).trans htop) htop (by positivity) hden
      _ = _ := by ring
  have htel (g : ℕ → ℂ) : ∑ j ∈ range N, (g (j+1)-g j)=g N-g 0 :=
    sum_range_sub ..
  have hdTel : ∑ j ∈ range N, (d j-d (j+1))=d 0-d N := by
    have := sum_range_sub d N
    rw [← neg_sub, ← this, ← sum_neg_distrib]; simp
  calc
    _ = ‖(z N*u N-z 0*u 0)-∑ j ∈ range N, z (j+1)*(u (j+1)-u j)‖ := by
      congr 1
      calc
        _ = ∑ j ∈ range N, ((z (j+1)*u (j+1)-z j*u j)-z (j+1)*(u (j+1)-u j)) :=
          sum_congr rfl fun j hj => hstep j (mem_range.mp hj)
        _ = _ := by rw [sum_sub_distrib,htel (fun j => z j*u j)]
    _ ≤ ‖z N*u N‖+‖z 0*u 0‖+∑ j ∈ range N, ‖z (j+1)*(u (j+1)-u j)‖ := by
      exact (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) (norm_sum_le ..))
    _ ≤ 2/(4*rho)+(2*Real.pi)/(4*rho)^2*(d 0-d N) := by
      rw [norm_mul, norm_mul, wave_norm,wave_norm,one_mul,one_mul]
      have hh := sum_le_sum (s:=range N) (fun j hj => hv j (mem_range.mp hj))
      rw [← mul_sum,hdTel] at hh
      apply add_le_add _ hh
      calc
        _ ≤ 1/(4*rho)+1/(4*rho) := add_le_add (hu N le_rfl) (hu 0 (Nat.zero_le _))
        _ = _ := by ring

theorem reciprocal_partial (A : ℝ) (M N : ℕ) (hM : 0<M) (hN : N≤M)
    (hA : 0<A) (hsmall : 2*A ≤ (M:ℝ)^2) :
    ‖∑ j ∈ range N, wave (-A/((M:ℝ)+j))‖ ≤ (3+5*Real.pi)*(M:ℝ)^2/A := by
  let X : ℝ := M
  have hx : 1 ≤ X := by dsimp [X]; exact_mod_cast (show 1 ≤ M by omega)
  have hx0 : 0<X := by linarith
  let d := fun j : ℕ => A/((X+j)*(X+j+1))
  let l := A/(6*X^2)
  have hl : 0<l := by dsimp [l]; positivity
  have denom (j:ℕ) : 0<X+j := by positivity
  have hrange (j : ℕ) (hj : j ≤ N) : l ≤ d j ∧ d j ≤ 1/2 := by
    have hj' : (j:ℝ) ≤ X := by dsimp [X]; exact_mod_cast hj.trans hN
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    constructor
    · apply div_le_div_of_nonneg_left hA.le (by positivity)
      calc
        _ ≤ (2*X)*(3*X) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    · apply (div_le_iff₀ (by positivity : 0 < (X+j)*(X+j+1))).mpr
      have hden : X^2 ≤ (X+j)*(X+j+1) := by rw [pow_two]; gcongr <;> linarith
      change 2*A ≤ X^2 at hsmall
      linarith
  have hdiff (j : ℕ) (_hj : j<N) : -A/(X+(j+1:ℕ)) = -A/(X+j)+d j := by
    dsimp [d]; push_cast; field_simp; ring
  have hmono (j : ℕ) (_hj : j<N) : d (j+1) ≤ d j := by
    apply div_le_div_of_nonneg_left hA.le (by positivity)
    push_cast; gcongr <;> linarith
  have H := monotone_increment (fun j:ℕ => -A/(X+j)) d N l hl hdiff hmono hrange
  apply H.trans
  have hzero : d 0 ≤ 6*l := by
    dsimp [d,l]; simp only [Nat.cast_zero,add_zero]
    calc
      _ ≤ A/X^2 := by apply div_le_div_of_nonneg_left hA.le (by positivity); rw [pow_two]; gcongr <;> linarith
      _ = _ := by field_simp
  have hde := (hrange N le_rfl).1
  calc
    _ ≤ 2/(4*l)+(2*Real.pi)/(4*l)^2*(6*l) := by gcongr; linarith
    _ = (3+9*Real.pi/2)*X^2/A := by dsimp [l]; field_simp; ring
    _ ≤ _ := by change _ ≤ (3+5*Real.pi)*X^2/A; gcongr; linarith [Real.pi_pos]

#print axioms monotone_increment
#print axioms reciprocal_partial
end
end AsalSecim.PhaseSum

namespace AsalSecim.PhaseSum
open Finset
open scoped ComplexConjugate
noncomputable section

theorem wave_conj (x : ℝ) : conj (wave x) = wave (-x) := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [show 2*Real.pi*(-x) = -(2*Real.pi*x) by ring, Complex.ofReal_neg]
  ring

theorem pair_reciprocal (X u v : ℝ) (hu : 0<u) (huv : u<v)
    (M N : ℕ) (hM : 0<M) (hN : N≤M) (hX : 0<X)
    (hsmall : 2*(X*(v-u)/(u*v)) ≤ (M:ℝ)^2) :
    ‖∑ j ∈ range N, wave (-X/(u*((M:ℝ)+j))) * conj (wave (-X/(v*((M:ℝ)+j))))‖ ≤
      (3+5*Real.pi)*(M:ℝ)^2*u*v/(X*(v-u)) := by
  let A := X*(v-u)/(u*v)
  have hv : 0<v := hu.trans huv
  have hA : 0<A := div_pos (mul_pos hX (sub_pos.mpr huv)) (mul_pos hu hv)
  have H := reciprocal_partial A M N hM hN hA hsmall
  have he (j : ℕ) :
      wave (-X/(u*((M:ℝ)+j))) * conj (wave (-X/(v*((M:ℝ)+j)))) =
      wave (-A/((M:ℝ)+j)) := by
    rw [wave_conj,← wave_add]
    congr 1; dsimp [A]; field_simp <;> ring
  simp_rw [he]
  apply H.trans_eq
  dsimp [A]
  field_simp <;> ring

/-- The precise quadratic estimate that exposes pairs of reciprocal phases. -/
theorem bilinear_correlation {ι κ : Type*} (J : Finset ι) (D : Finset κ)
    (a : κ → ℂ) (b : ι → ℂ) (z : κ → ι → ℂ) :
    ‖∑ j ∈ J, b j * ∑ d ∈ D, a d * z d j‖ ^ 2 ≤
    (∑ j ∈ J, ‖b j‖^2) * ∑ d ∈ D, ∑ k ∈ D,
      ‖a d‖ * ‖a k‖ * ‖∑ j ∈ J, z d j * conj (z k j)‖ := by
  let S := fun j => ∑ d ∈ D, a d*z d j
  have hCS : ‖∑ j ∈ J, b j*S j‖^2 ≤ (∑ j ∈ J, ‖b j‖^2)*∑ j ∈ J, ‖S j‖^2 := by
    have h := norm_sum_le J (fun j => b j*S j)
    simp only [norm_mul] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (sum_mul_sq_le_sq_mul_sq J (fun j => ‖b j‖) (fun j => ‖S j‖))
  apply hCS.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  have he : ((∑ j ∈ J, ‖S j‖^2 : ℝ):ℂ) =
      ∑ d ∈ D, ∑ k ∈ D, (a d*conj (a k)) * ∑ j ∈ J, z d j*conj (z k j) := by
    push_cast
    simp_rw [← Complex.mul_conj']
    unfold S
    conv_rhs => rw [sum_comm]
    simp only [map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro d _
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro j _
    ring
  have hnorm := congrArg (fun w : ℂ => ‖w‖) he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
  rw [hnorm]
  apply (norm_sum_le ..).trans
  apply sum_le_sum; intro d _
  apply (norm_sum_le ..).trans
  apply sum_le_sum; intro k _
  simp [norm_mul]

#print axioms pair_reciprocal
#print axioms bilinear_correlation
end
end AsalSecim.PhaseSum

namespace AsalSecim.PhaseSum
open Finset
open scoped ComplexConjugate
noncomputable section

theorem shift_error (z : ℕ → ℂ) (N h : ℕ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖(∑ j ∈ range N, z j) - ∑ j ∈ range N, z (h+j)‖ ≤ 2*h := by
  have he : (∑ j ∈ range N, z j) - ∑ j ∈ range N, z (h+j) =
      (∑ j ∈ range h, z j) - ∑ j ∈ range h, z (N+j) := by
    have hh := sum_range_add z h N
    have hn := sum_range_add z N h
    rw [Nat.add_comm N h] at hn
    linear_combination hh-hn
  have single (d : ℕ) : ‖∑ j ∈ range h, z (d+j)‖ ≤ h := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j ∈ range h, (1:ℝ) := sum_le_sum (fun _ _ => hz _)
      _ = _ := by simp
  rw [he]
  apply (norm_sub_le ..).trans
  have h₀ := single 0
  simp only [Nat.zero_add] at h₀
  linarith [single N]

theorem close_count (H q d : ℕ) :
    ((range H).filter (fun k => d < k+q ∧ k < d+q)).card ≤ 2*q := by
  calc
    _ ≤ (Ico (d+1-q) (d+q)).card := by
      apply card_le_card; intro k hk
      have h := (mem_filter.mp hk).2
      exact mem_Ico.mpr ⟨by omega,h.2⟩
    _ ≤ _ := by rw [Nat.card_Ico]; omega

/-- A differencing estimate with an explicit allowance for pairs with close shifts. -/
theorem differencing (z : ℕ → ℂ) (N H q : ℕ) (hH : 0<H) (B : ℝ) (hB : 0≤B)
    (hz : ∀ j, ‖z j‖ ≤ 1)
    (hc : ∀ d ∈ range H, ∀ k ∈ range H, (k+q ≤ d ∨ d+q ≤ k) →
      ‖∑ j ∈ range N, z (d+j)*conj (z (k+j))‖ ≤ B) :
    ‖∑ j ∈ range N, z j‖ ≤
      2*H + Real.sqrt ((N:ℝ)*H*(2*q*N+H*B)) / H := by
  let S := ∑ j ∈ range N, z j
  let T := ∑ j ∈ range N, ∑ d ∈ range H, z (d+j)
  have hH' : (0:ℝ)<H := by exact_mod_cast hH
  have hsum : ‖(H:ℂ)*S-T‖ ≤ (H:ℝ)*(2*H) := by
    have he : (H:ℂ)*S-T=∑ d ∈ range H, (S-∑ j ∈ range N,z (d+j)) := by
      dsimp [T]; rw [sum_comm (s:=range N),sum_sub_distrib]; simp
    rw [he]; apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _d ∈ range H, (2*(H:ℝ)) := by
        apply sum_le_sum; intro d hd
        apply (shift_error z N d hz).trans
        gcongr; exact_mod_cast (mem_range.mp hd).le
      _ = _ := by simp
  have hp (d : ℕ) (hd : d ∈ range H) : ∑ k ∈ range H,
      ‖∑ j ∈ range N, z (d+j)*conj (z (k+j))‖ ≤ (2*q:ℝ)*N+H*B := by
    let near := (range H).filter (fun k => d < k+q ∧ k < d+q)
    have hnear := close_count H q d
    calc
      _ ≤ ∑ k ∈ range H, ((if d < k+q ∧ k < d+q then (N:ℝ) else 0)+B) := by
        apply sum_le_sum; intro k hk
        split_ifs with h
        · apply le_trans _ (le_add_of_nonneg_right hB)
          apply (norm_sum_le ..).trans
          calc
            _ ≤ ∑ _j ∈ range N, (1:ℝ) := by
              apply sum_le_sum; intro j _
              rw [norm_mul, RCLike.norm_conj]; simpa using mul_le_mul (hz (d+j)) (hz (k+j)) (norm_nonneg _) zero_le_one
            _ = _ := by simp
        · simpa using hc d hd k hk (by omega)
      _ = (near.card:ℝ)*N+H*B := by rw [sum_add_distrib,← sum_filter]; simp [near]
      _ ≤ _ := by gcongr; exact_mod_cast hnear
  have hquad := bilinear_correlation (range N) (range H) (fun _ => (1:ℂ))
    (fun _ => (1:ℂ)) (fun d j => z (d+j))
  simp only [norm_one,one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hquad
  have hT : ‖T‖^2 ≤ (N:ℝ)*H*(2*q*N+H*B) := by
    apply hquad.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hh := sum_le_sum (s:=range H) hp
    simpa only [sum_const,nsmul_eq_mul,card_range] using hh
  have hTs : ‖T‖ ≤ Real.sqrt ((N:ℝ)*H*(2*q*N+H*B)) :=
    Real.le_sqrt_of_sq_le hT
  have htriangle : ‖(H:ℂ)*S‖ ≤ ‖(H:ℂ)*S-T‖+‖T‖ := by
    convert norm_add_le ((H:ℂ)*S-T) T using 1 <;> simp
  rw [norm_mul,Complex.norm_natCast] at htriangle
  change ‖S‖ ≤ _
  have hm : (H:ℝ)*‖S‖ ≤ (H:ℝ)*(2*H+Real.sqrt ((N:ℝ)*H*(2*q*N+H*B))/H) := by
    calc
      _ ≤ (H:ℝ)*(2*H)+Real.sqrt ((N:ℝ)*H*(2*q*N+H*B)) := by linarith
      _ = _ := by field_simp
  exact (mul_le_mul_iff_right₀ hH').mp hm

#print axioms differencing
end
end AsalSecim.PhaseSum

namespace AsalSecim.PhaseSum
open Finset
open scoped ComplexConjugate
noncomputable section

theorem swap_correlation (s : Finset ℕ) (f g : ℕ → ℂ) :
    ‖∑ j ∈ s, f j*conj (g j)‖ = ‖∑ j ∈ s, g j*conj (f j)‖ := by
  rw [← Complex.norm_conj (∑ j ∈ s, f j*conj (g j))]
  simp only [map_sum,map_mul,Complex.conj_conj,mul_comm]

def rectWave (X : ℝ) (Q M d j : ℕ) := wave (-X/(((Q:ℝ)+d)*((M:ℝ)+j)))

theorem far_pair (X : ℝ) (hX : 0<X) (Q M q N : ℕ) (hQ : 0<Q) (hM : 0<M)
    (hq : 0<q) (hN : N≤M) (hsmall : 2*X ≤ (Q:ℝ)*M^2)
    {d k : ℕ} (hd : d<Q) (hk : k<Q) (hgap : d+q≤k ∨ k+q≤d) :
    ‖∑ j ∈ range N, rectWave X Q M d j * conj (rectWave X Q M k j)‖ ≤
      4*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q) := by
  have hf (a b : ℕ) (ha : a<Q) (hb : b<Q) (hg : a+q≤b) :
      ‖∑ j ∈ range N, rectWave X Q M a j * conj (rectWave X Q M b j)‖ ≤
        4*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q) := by
    let u := (Q:ℝ)+a
    let v := (Q:ℝ)+b
    have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
    have hu : 0<u := by dsimp [u]; positivity
    have hv : 0<v := by dsimp [v]; positivity
    have hgap' : (q:ℝ) ≤ v-u := by
      dsimp [u,v]
      have hh : (a:ℝ)+q ≤ b := by exact_mod_cast hg
      linarith
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have huv : u<v := by linarith
    have hD : 2*(X*(v-u)/(u*v)) ≤ (M:ℝ)^2 := by
      rw [mul_div_assoc',div_le_iff₀ (mul_pos hu hv)]
      have h1 : 2*X*(v-u) ≤ 2*X*v := by gcongr <;> linarith
      have h2 : (Q:ℝ) ≤ u := by dsimp [u]; exact le_add_of_nonneg_right (Nat.cast_nonneg a)
      nlinarith [mul_le_mul_of_nonneg_right hsmall hv.le,
        mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg (sq_nonneg (M:ℝ)) hv.le)]
    apply (pair_reciprocal X u v hu huv M N hM hN hX hD).trans
    have ha' : u ≤ 2*Q := by
      dsimp [u]
      have hh : (a:ℝ) ≤ Q := by exact_mod_cast ha.le
      linarith
    have hb' : v ≤ 2*Q := by
      dsimp [v]
      have hh : (b:ℝ) ≤ Q := by exact_mod_cast hb.le
      linarith
    have hc : 0 ≤ (3+5*Real.pi)*(M:ℝ)^2 := by positivity
    apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
    calc
      _ = ((3+5*Real.pi)*(M:ℝ)^2)*(u*v) := by ring
      _ ≤ ((3+5*Real.pi)*(M:ℝ)^2)*((2*Q)*(2*Q)) := by gcongr
      _ = _ := by ring
  rcases hgap with h|h
  · exact hf _ _ hd hk h
  · rw [swap_correlation]; exact hf _ _ hk hd h

/-- A dyadic Type II rectangle; coefficients may be arbitrary and both endpoints of
the unweighted inner summation may vary through prefixes. -/
theorem rectangular_bilinear (X : ℝ) (hX : 0<X) (Q M q N : ℕ)
    (hQ : 0<Q) (hM : 0<M) (hq : 0<q) (hN : N≤M) (hsmall : 2*X ≤ (Q:ℝ)*M^2)
    (a b : ℕ → ℂ) (ha : ∀ d ∈ range Q, ‖a d‖ ≤ 1) (hb : ∀ j ∈ range N, ‖b j‖ ≤ 1) :
    ‖∑ j ∈ range N, b j*∑ d ∈ range Q, a d*rectWave X Q M d j‖^2 ≤
      (N:ℝ)*Q*(2*q*N+Q*(4*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q))) := by
  let B := 4*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q)
  have hB : 0≤B := by dsimp [B]; positivity
  let corr := fun d k => ‖∑ j ∈ range N, rectWave X Q M d j*conj (rectWave X Q M k j)‖
  have hnear (d k : ℕ) : corr d k ≤ N := by
    apply (norm_sum_le ..).trans
    simp [rectWave,wave_norm,norm_mul,Complex.norm_conj]
  have hrow (d : ℕ) (hd : d ∈ range Q) :
      ∑ k ∈ range Q, ‖a d‖*‖a k‖*corr d k ≤ (2*q:ℝ)*N+Q*B := by
    calc
      _ ≤ ∑ k ∈ range Q, ((if d<k+q ∧ k<d+q then (N:ℝ) else 0)+B) := by
        apply sum_le_sum; intro k hk
        have hcoef : ‖a d‖*‖a k‖ ≤ 1 := by simpa using mul_le_mul (ha d hd) (ha k hk) (norm_nonneg _) zero_le_one
        apply (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans
        split_ifs with h
        · linarith [hnear d k]
        · simpa [B,corr] using far_pair X hX Q M q N hQ hM hq hN hsmall
            (mem_range.mp hd) (mem_range.mp hk) (by omega)
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter]; simp only [sum_const,nsmul_eq_mul,card_range]
        gcongr; exact_mod_cast close_count Q q d
  have hsum := sum_le_sum (s:=range Q) hrow
  simp only [sum_const,nsmul_eq_mul,card_range] at hsum
  have hbs : ∑ j ∈ range N, ‖b j‖^2 ≤ N := by
    calc
      _ ≤ ∑ _j ∈ range N, (1:ℝ) := sum_le_sum (fun j hj => pow_le_one₀ (norm_nonneg _) (hb _ hj))
      _ = _ := by simp
  apply (bilinear_correlation (range N) (range Q) a b (rectWave X Q M)).trans
  rw [mul_assoc (N:ℝ)]
  exact mul_le_mul hbs hsum (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))) (Nat.cast_nonneg _)

#print axioms rectangular_bilinear
end
end AsalSecim.PhaseSum

namespace AsalSecim.ReciprocalKernel
open scoped BigOperators
noncomputable section

/-- A product of reciprocal translates. Every offset is a nonnegative integer. -/
def kernel (o : List ℕ) (x : ℝ) : ℝ :=
  (o.map (fun a => (x+(a:ℝ))⁻¹)).prod

/-- Positive summands for one divided difference, using the product rule for differences. -/
def branches (h : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | a::l => (a::(a+h)::l)::((branches h l).map (fun t => (a+h)::t))

theorem length_branches (h : ℕ) (o : List ℕ) : (branches h o).length=o.length := by
  induction o with
  | nil => rfl
  | cons a l ih => simp [branches,ih]

theorem branch_shape (h : ℕ) (o t : List ℕ) (ht : t ∈ branches h o) :
    t.length = o.length+1 := by
  induction o generalizing t with
  | nil => simp [branches] at ht
  | cons a l ih =>
    simp only [branches,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨v,hv,rfl⟩
    · simp
    · simp [ih _ hv]

theorem branch_offsets (h B : ℕ) (o t : List ℕ) (ho : ∀ a ∈ o, a ≤ B)
    (ht : t ∈ branches h o) : ∀ b ∈ t, b ≤ B+h := by
  induction o generalizing t with
  | nil => simp [branches] at ht
  | cons a l ih =>
    have ha := ho a (by simp)
    have hl : ∀ b ∈ l, b ≤ B := fun b hb => ho b (by simp [hb])
    simp only [branches,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨v,hv,rfl⟩
    · intro b hb; simp only [List.mem_cons] at hb
      rcases hb with rfl|rfl|hb <;> first | omega | exact (hl _ hb).trans (by omega)
    · intro b hb; rcases List.mem_cons.mp hb with rfl|hb
      · omega
      · exact ih _ hl hv _ hb

theorem kernel_diff (h : ℕ) (o : List ℕ) (x : ℝ) (hx : 0<x) :
    kernel o x-kernel o (x+h) = h*((branches h o).map (fun t => kernel t x)).sum := by
  induction o with
  | nil => simp [kernel,branches]
  | cons a l ih =>
    have ha : 0<x+a := by positivity
    have hb : 0<x+(a+h:ℕ) := by positivity
    have hshift : x+h+a=x+(a+h:ℕ) := by push_cast; ring
    have hlin : ∀ ts : List (List ℕ),
        (ts.map (fun t => kernel ((a+h)::t) x)).sum =
        (x+(a+h:ℕ))⁻¹ * (ts.map (fun t => kernel t x)).sum := by
      intro ts; induction ts with
      | nil => simp
      | cons t ts hs => simp only [List.map_cons,List.sum_cons,hs,mul_add]; rfl
    have hfrac : (x+a)⁻¹-(x+(a+h:ℕ))⁻¹ =
        h*(x+a)⁻¹*(x+(a+h:ℕ))⁻¹ := by push_cast at *; field_simp <;> ring
    change (x+a)⁻¹*kernel l x-(x+h+a)⁻¹*kernel l (x+h) = _
    rw [hshift]
    simp only [branches,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,hlin]
    change _ = h*((x+a)⁻¹*((x+(a+h:ℕ))⁻¹*kernel l x)+_)
    linear_combination (norm := ring) (kernel l x)*hfrac + (x+(a+h:ℕ))⁻¹*ih

theorem kernel_size (o : List ℕ) (B : ℕ) (x : ℝ) (hx : 0<x)
    (ho : ∀ a ∈ o, a ≤ B) :
    (x+B)⁻¹^o.length ≤ kernel o x ∧ kernel o x ≤ x⁻¹^o.length := by
  induction o with
  | nil => simp [kernel]
  | cons a l ih =>
    have ha := ho a (by simp)
    have hi := ih (fun b hb => ho b (by simp [hb]))
    have hb : x+a ≤ x+B := by gcongr
    have hp : 0<x+a := by positivity
    have hl := inv_anti₀ hp hb
    have hu := inv_anti₀ hx (show x ≤ x+a by exact le_add_of_nonneg_right (Nat.cast_nonneg a : (0:ℝ)≤a))
    change _ ≤ (x+a)⁻¹*kernel l x ∧ (x+a)⁻¹*kernel l x ≤ _
    simp only [List.length_cons,pow_succ']
    exact ⟨mul_le_mul hl hi.1 (by positivity) (by positivity),
      mul_le_mul hu hi.2 ((by positivity : 0 ≤ (x+B)⁻¹^l.length).trans hi.1) (by positivity)⟩

def difference (steps : List ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  match steps with
  | [] => f
  | h::hs => fun x => difference hs f x - difference hs f (x+h)

/-- All r-th differences have the expected size, with explicit constants, including nonuniform steps. -/
theorem difference_corridor (steps o : List ℕ) (B : ℕ) (ho : ∀ a ∈ o, a≤B)
    (x : ℝ) (hx : 0<x) :
    ((steps.prod * o.length.ascFactorial steps.length : ℕ):ℝ) *
        (x+(B+steps.sum:ℕ))⁻¹^(o.length+steps.length) ≤ difference steps (kernel o) x ∧
    difference steps (kernel o) x ≤
      ((steps.prod * o.length.ascFactorial steps.length:ℕ):ℝ) * x⁻¹^(o.length+steps.length) := by
  induction steps using List.reverseRecOn generalizing o B x with
  | nil => simpa [difference] using kernel_size o B x hx ho
  | append_singleton steps h ih =>
    have happ : ∀ (s : List ℕ) (f : ℝ → ℝ) (x : ℝ),
        difference (s++[h]) f x = difference s (fun y => f y - f (y+h)) x := by
      intro s; induction s with
      | nil => intros; rfl
      | cons a s hi => intro f y; simp [difference,hi]
    have hadd : ∀ (s : List ℕ) (f g : ℝ → ℝ) (x : ℝ),
        difference s (fun y => f y+g y) x=difference s f x+difference s g x := by
      intro s; induction s with
      | nil => intros; rfl
      | cons a s hi => intro f g y; simp only [difference,hi]; ring
    have hmul : ∀ (s : List ℕ) (f : ℝ → ℝ) (c x : ℝ),
        difference s (fun y => c*f y) x=c*difference s f x := by
      intro s; induction s with
      | nil => intros; rfl
      | cons a s hi => intro f c y; simp only [difference,hi]; ring
    have hcongr : ∀ (s : List ℕ) (f g : ℝ→ℝ), (∀ y, 0<y → f y=g y) →
        ∀ y, 0<y → difference s f y=difference s g y := by
      intro s; induction s with
      | nil => intro f g h; exact h
      | cons a s hi => intro f g H y hy; simp only [difference,hi f g H y hy,hi f g H (y+a) (by positivity)]
    have hsum : ∀ (ts : List (List ℕ)), difference steps (fun y => (ts.map (fun t => kernel t y)).sum) x =
        (ts.map (fun t => difference steps (kernel t) x)).sum := by
      intro ts; induction ts with
      | nil =>
        have hh := hmul steps (fun _ => 0) 0 x
        simpa using hh
      | cons t ts ht => simp only [List.map_cons,List.sum_cons,hadd,ht]
    have hval : difference (steps++[h]) (kernel o) x =
        h*((branches h o).map (fun t => difference steps (kernel t) x)).sum := by
      rw [happ,hcongr steps _ _ (kernel_diff h o) x hx,hmul,hsum]
    let C : ℝ := ((steps.prod * (o.length+1).ascFactorial steps.length:ℕ):ℝ)
    let lo := C*(x+(B+h+steps.sum:ℕ))⁻¹^(o.length+1+steps.length)
    let hi := C*x⁻¹^(o.length+1+steps.length)
    have ht (t : List ℕ) (ht : t ∈ branches h o) :
        lo ≤ difference steps (kernel t) x ∧ difference steps (kernel t) x ≤ hi := by
      have hs := ih t (B+h) (branch_offsets _ _ _ _ ho ht) x hx
      simpa only [lo,hi,C,branch_shape _ _ _ ht] using hs
    have sum_bounds (ts : List (List ℕ)) (hst : ∀ t ∈ ts, t ∈ branches h o) :
        ts.length*lo ≤ (ts.map (fun t => difference steps (kernel t) x)).sum ∧
        (ts.map (fun t => difference steps (kernel t) x)).sum ≤ ts.length*hi := by
      induction ts with
      | nil => simp
      | cons t ts ih =>
        have hh := ht t (hst t (by simp))
        have hs := ih (fun v hv => hst v (by simp [hv]))
        simp only [List.length_cons,Nat.cast_add_one,List.map_cons,List.sum_cons]
        constructor <;> nlinarith [hh.1,hh.2,hs.1,hs.2]
    have hs := sum_bounds (branches h o) (fun _ ht => ht)
    rw [length_branches] at hs
    rw [hval]
    have h₁ := mul_le_mul_of_nonneg_left hs.1 (Nat.cast_nonneg h : (0:ℝ)≤h)
    have h₂ := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg h : (0:ℝ)≤h)
    simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton,
      List.prod_append,List.prod_singleton] at *
    have hl := (Nat.ascFactorial_succ (n:=o.length) (k:=steps.length)).trans (Nat.succ_ascFactorial o.length steps.length).symm
    simp only [lo,hi,C,Nat.cast_mul] at h₁ h₂
    rw [hl]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] at h₁ h₂ ⊢
    convert And.intro h₁ h₂ using 1 <;> ring_nf

#print axioms difference_corridor
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

/-- Cancellation after any finite list of differencing steps. The two parameters
bound the final first differences uniformly, including the right endpoint. -/
theorem kernel_oscillation (s o : List ℕ) (B M N : ℕ) (A lo hi : ℝ)
    (ho : ∀ a ∈ o, a≤B) (hM : 0<M) (hA : 0<A) (hlo : 0<lo) (hhi : hi≤1/2)
    (hl : lo ≤ A*(((1::s).prod * o.length.ascFactorial (1::s).length:ℕ):ℝ)*
      (((M:ℝ)+N+(B+(1::s).sum:ℕ))⁻¹)^ (o.length+(1::s).length))
    (hu : A*(((1::s).prod * o.length.ascFactorial (1::s).length:ℕ):ℝ)*
      ((M:ℝ)⁻¹)^ (o.length+(1::s).length) ≤ hi) :
    ‖∑ j ∈ range N, wave (-A*difference s (kernel o) ((M:ℝ)+j))‖ ≤
      2/(4*lo) + (2*Real.pi)/(4*lo)^2 * hi := by
  let d := fun j : ℕ => A*difference (1::s) (kernel o) ((M:ℝ)+j)
  have hmpos : (0:ℝ)<M := by exact_mod_cast hM
  have hr (j : ℕ) (hj : j ≤ N) : lo ≤ d j ∧ d j ≤ hi := by
    have H := difference_corridor (1::s) o B ho ((M:ℝ)+j) (by positivity)
    dsimp [d]
    constructor
    · apply hl.trans
      calc
        _ ≤ A*(((1::s).prod*o.length.ascFactorial (1::s).length:ℕ):ℝ)*
            (((M:ℝ)+j+(B+(1::s).sum:ℕ))⁻¹)^(o.length+(1::s).length) := by
          gcongr
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left H.1 hA.le
    · apply le_trans _ hu
      calc
        _ ≤ A*((((1::s).prod*o.length.ascFactorial (1::s).length:ℕ):ℝ)*
            (((M:ℝ)+j)⁻¹)^(o.length+(1::s).length)) := mul_le_mul_of_nonneg_left H.2 hA.le
        _ ≤ _ := by rw [← mul_assoc]; gcongr <;> linarith [(Nat.cast_nonneg j : (0:ℝ)≤j)]
  have hs (j:ℕ) : (M:ℝ)+(j+1:ℕ)=((M:ℝ)+j)+1 := by push_cast; ring
  have hd (j : ℕ) (_hj : j<N) :
      -A*difference s (kernel o) ((M:ℝ)+(j+1:ℕ)) = -A*difference s (kernel o) ((M:ℝ)+j)+d j := by
    unfold d; simp only [difference, Nat.cast_one, hs]; ring
  have hmono (j : ℕ) (_hj : j<N) : d (j+1) ≤ d j := by
    have H := (difference_corridor (1::1::s) o B ho ((M:ℝ)+j) (by positivity)).1
    have hp : 0 ≤ difference (1::1::s) (kernel o) ((M:ℝ)+j) := le_trans (by positivity) H
    replace hp : 0 ≤ difference (1::s) (kernel o) ((M:ℝ)+j) -
      difference (1::s) (kernel o) (((M:ℝ)+j)+1) := by simpa only [difference, Nat.cast_one] using hp
    dsimp only [d]; rw [hs]; exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) hA.le
  have H := monotone_increment (fun j:ℕ => -A*difference s (kernel o) ((M:ℝ)+j)) d N lo hlo
    hd hmono (fun j hj => ⟨(hr j hj).1,(hr j hj).2.trans hhi⟩)
  apply H.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [(hr 0 (Nat.zero_le _)).2,(hr N le_rfl).1]

#print axioms kernel_oscillation
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
open scoped ComplexConjugate
noncomputable section

def iterBound (N H q : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => B
  | r+1 => 2*H + Real.sqrt ((N:ℝ)*H*(2*q*N+H*iterBound N H q B r))/H

theorem iterBound_nonneg (N H q : ℕ) {B : ℝ} (hB : 0≤B) (r : ℕ) :
    0 ≤ iterBound N H q B r := by
  cases r with
  | zero => exact hB
  | succ r => simp only [iterBound]; positivity

def diffWave (f : ℝ → ℝ) (A : ℝ) (s : List ℕ) (M j : ℕ) : ℂ :=
  wave (A*difference s f ((M:ℝ)+j))

theorem correlation_step (f : ℝ → ℝ) (A : ℝ) (s : List ℕ) (M N a b : ℕ)
    (hab : a≤b) :
    (∑ j ∈ range N, diffWave f A s M (a+j)*conj (diffWave f A s M (b+j))) =
    ∑ j ∈ range N, diffWave f A ((b-a)::s) (M+a) j := by
  apply sum_congr rfl
  intro j _
  unfold diffWave
  rw [wave_conj, ← wave_add]
  simp only [difference]
  have h₁ : ((M+a:ℕ):ℝ)+j=(M:ℝ)+(a+j:ℕ) := by push_cast; ring
  have h₂ : ((M+a:ℕ):ℝ)+j+(b-a:ℕ)=(M:ℝ)+(b+j:ℕ) := by
    rw [Nat.cast_sub hab]; push_cast; ring
  rw [h₁,show (M:ℝ)+(a+j:ℕ)+(b-a:ℕ)=(M:ℝ)+(b+j:ℕ) by rwa [←h₁]]
  congr 1; ring

/-- All shifts at the last level may be chosen independently. The starting
offset can move forward by at most H at each application of differencing. -/
theorem iterate_differences (f : ℝ → ℝ) (A : ℝ) (N H q : ℕ) (hH : 0<H) (hq : 0<q)
    (B : ℝ) (hB : 0≤B) (r M : ℕ) (s : List ℕ)
    (hleaf : ∀ (v : List ℕ), v.length=r → (∀ h ∈ v, q≤h ∧ h<H) →
      ∀ t ≤ r*H, ‖∑ j ∈ range N, diffWave f A (v++s) (M+t) j‖ ≤ B) :
    ‖∑ j ∈ range N, diffWave f A s M j‖ ≤ iterBound N H q B r := by
  induction r generalizing M s with
  | zero =>
    simpa [iterBound] using hleaf [] rfl (by simp) 0 (by simp)
  | succ r ih =>
    apply differencing _ _ _ _ hH _ (iterBound_nonneg _ _ _ hB r)
      (fun j => (wave_norm _).le)
    intro d hd k hk hgap
    have ordered (a b : ℕ) (ha : a<H) (hb : b<H) (hab : a+q≤b) :
        ‖∑ j ∈ range N, diffWave f A s M (a+j)*conj (diffWave f A s M (b+j))‖ ≤
        iterBound N H q B r := by
      rw [correlation_step _ _ _ _ _ _ _ (by omega)]
      apply ih
      intro v hv hvv t ht
      have he := hleaf (v++[b-a]) (by simp [hv]) (by
        intro h hh
        rcases List.mem_append.mp hh with hh | hh
        · exact hvv _ hh
        · obtain rfl := List.mem_singleton.mp hh; constructor <;> omega) (a+t)
          (by rw [Nat.succ_mul]; omega)
      simpa only [List.append_assoc,List.singleton_append,Nat.add_assoc] using he
    rcases hgap with h|h
    · rw [swap_correlation]
      exact ordered k d (mem_range.mp hk) (mem_range.mp hd) h
    · exact ordered d k (mem_range.mp hd) (mem_range.mp hk) h

#print axioms iterate_differences
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
noncomputable section

/-- A power saving survives any fixed number of applications; all constants
are uniform in the prefix length N. -/
theorem iteration_rate (N H q : ℕ) (M B : ℝ) (hN : (N:ℝ)≤M) (hH : 0<H)
    (hB : 0≤B) (r : ℕ) (w : ℝ) (hw : 0≤w) (hw1 : w≤1)
    (hshift : (H:ℝ)≤M*w^(2^r)) (hnear : 2*(q:ℝ)≤H*w^(2^r))
    (hleaf : B≤M*w^(2^r)) :
    iterBound N H q B r ≤ 5*M*w := by
  have hM : 0≤M := (Nat.cast_nonneg N).trans hN
  induction r generalizing w with
  | zero =>
    simp only [pow_zero,pow_one] at hleaf
    change B ≤ _
    nlinarith [mul_nonneg hM hw]
  | succ r ih =>
    have hHpos : (0:ℝ)<H := by exact_mod_cast hH
    have he : (w^2)^(2^r) = w^(2^(r+1)) := by rw [← pow_mul,pow_succ (2:ℕ) r,Nat.mul_comm]
    have hw2 : w^2 ≤ 1 := pow_le_one₀ hw hw1
    have hinner := ih (w^2) (sq_nonneg _) hw2 (by rwa [he]) (by rwa [he]) (by rwa [he])
    have hp : w^(2^(r+1)) ≤ w^2 := by
      rw [←he]
      simpa using pow_le_pow_of_le_one (sq_nonneg w) hw2 (Nat.one_le_two_pow (n:=r))
    have hsmall := hshift.trans (mul_le_mul_of_nonneg_left hp hM)
    have hq' := hnear.trans (mul_le_mul_of_nonneg_left hp hHpos.le)
    have hrow : 2*(q:ℝ)*N+H*iterBound N H q B r ≤ (H*w^2)*M+H*(5*M*w^2) := by
      exact add_le_add (mul_le_mul hq' hN (Nat.cast_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hinner hHpos.le)
    have hs : (N:ℝ)*H*(2*q*N+H*iterBound N H q B r) ≤ (3*M*H*w)^2 := by
      calc
        _ ≤ (M*H)*((H*w^2)*M+H*(5*M*w^2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hN hHpos.le) hrow _ (by positivity)
          have hnn := iterBound_nonneg N H q hB r
          positivity
        _ ≤ _ := by nlinarith [sq_nonneg (M*H*w)]
    have hr := (Real.sqrt_le_iff).mpr (And.intro (by positivity : 0 ≤ 3*M*H*w) hs)
    have hdiv : Real.sqrt ((N:ℝ)*H*(2*q*N+H*iterBound N H q B r))/H ≤ 3*M*w := by
      apply (div_le_iff₀ hHpos).mpr
      convert hr using 1 <;> ring
    have hw' : w^2≤w := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hw1)]
    have hlast := hsmall.trans (mul_le_mul_of_nonneg_left hw' hM)
    rw [iterBound]
    linarith

#print axioms iteration_rate
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

def lowerKernel (s o : List ℕ) (M N B : ℕ) : ℝ :=
  ((s.prod*o.length.ascFactorial s.length:ℕ):ℝ) *
    (((M:ℝ)+N+(B+s.sum:ℕ))⁻¹)^(o.length+s.length)

def upperKernel (s o : List ℕ) (M : ℕ) : ℝ :=
  ((s.prod*o.length.ascFactorial s.length:ℕ):ℝ)*((M:ℝ)⁻¹)^(o.length+s.length)

theorem window_kernel (s o : List ℕ) (M N B j : ℕ) (hM : 0<M) (hj : j≤N)
    (ho : ∀ a ∈ o, a≤B) :
    lowerKernel s o M N B ≤ difference s (kernel o) ((M:ℝ)+j) ∧
      difference s (kernel o) ((M:ℝ)+j) ≤ upperKernel s o M := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hj' : (j:ℝ)≤N := by exact_mod_cast hj
  have bounds := difference_corridor s o B ho ((M:ℝ)+j) (by positivity)
  constructor
  · apply le_trans _ bounds.1
    unfold lowerKernel
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply inv_anti₀ (by positivity)
    linarith
  · apply bounds.2.trans
    unfold upperKernel
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ hm (le_add_of_nonneg_right (Nat.cast_nonneg j))

theorem linear_difference (s : List ℕ) (f g : ℝ→ℝ) (a b x : ℝ) :
    difference s (fun u => a*f u+b*g u) x = a*difference s f x+b*difference s g x := by
  induction s generalizing x with
  | nil => rfl
  | cons h s ih => simp only [difference,ih]; ring

theorem mixed_increment_bounds (s : List ℕ) (M N j : ℕ) (hM : 0<M) (hj : j≤N)
    (a b : ℝ) (ha : 0≤a) :
    a*lowerKernel s [0] M N 0- |b| *upperKernel s [0,0] M ≤
      difference s (fun x => a*kernel [0] x+b*kernel [0,0] x) ((M:ℝ)+j) ∧
    difference s (fun x => a*kernel [0] x+b*kernel [0,0] x) ((M:ℝ)+j) ≤
      a*upperKernel s [0] M+ |b| *upperKernel s [0,0] M := by
  have h₁ := window_kernel s [0] M N 0 j hM hj (by simp)
  have h₂ := window_kernel s [0,0] M N 0 j hM hj (by simp)
  have hnon : 0 ≤ difference s (kernel [0,0]) ((M:ℝ)+j) := by
    apply le_trans _ h₂.1
    unfold lowerKernel; positivity
  have hmag : |b*difference s (kernel [0,0]) ((M:ℝ)+j)| ≤ |b| *upperKernel s [0,0] M := by
    rw [abs_mul,abs_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_left h₂.2 (abs_nonneg _)
  rw [linear_difference]
  obtain ⟨hneg,hpos⟩ := abs_le.mp hmag
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁.1 ha]
  · linarith [mul_le_mul_of_nonneg_left h₁.2 ha]

theorem mixed_oscillation (s : List ℕ) (M N : ℕ) (hM : 0<M)
    (a b lo hi : ℝ) (ha : 0≤a) (hlo : 0<lo) (hhi : hi≤1/2)
    (hfirst : lo ≤ a*lowerKernel (1::s) [0] M N 0- |b| *upperKernel (1::s) [0,0] M)
    (hup : a*upperKernel (1::s) [0] M+ |b| *upperKernel (1::s) [0,0] M ≤ hi)
    (hsecond : 0≤a*lowerKernel (1::1::s) [0] M N 0- |b| *upperKernel (1::1::s) [0,0] M) :
    ‖∑ j ∈ range N, diffWave (fun x => a*kernel [0] x+b*kernel [0,0] x) (-1) s M j‖ ≤
      2/(4*lo)+(2*Real.pi)/(4*lo)^2*hi := by
  let f := fun x => a*kernel [0] x+b*kernel [0,0] x
  let d := fun j : ℕ => difference (1::s) f ((M:ℝ)+j)
  have hs (j : ℕ) : (M:ℝ)+(j+1:ℕ)=((M:ℝ)+j)+1 := by push_cast; ring
  have hd (j : ℕ) (hj : j≤N) : lo≤d j ∧ d j≤hi := by
    have hh := mixed_increment_bounds (1::s) M N j hM hj a b ha
    exact ⟨hfirst.trans hh.1,hh.2.trans hup⟩
  have hmon (j : ℕ) (hj : j<N) : d (j+1)≤d j := by
    have p := hsecond.trans (mixed_increment_bounds (1::1::s) M N j hM hj.le a b ha).1
    dsimp only [d]; rw [hs]
    exact sub_nonneg.mp (by simpa only [difference, Nat.cast_one, f] using p)
  have H := monotone_increment (fun j:ℕ => -difference s f ((M:ℝ)+j)) d N lo hlo
    (by intro j hj; simp only [hs,d,difference,Nat.cast_one]; ring) hmon
    (fun j hj => ⟨(hd j hj).1,(hd j hj).2.trans hhi⟩)
  simp only [diffWave,neg_one_mul]
  apply H.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [(hd 0 (by omega)).2,(hd N le_rfl).1]

#print axioms mixed_oscillation
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

/-- Combine all levels of the mixed phase test. The bounds can depend on
the list of individual shifts and on the translated origin of the leaf. -/
theorem mixed_test (N M H q r : ℕ) (a b w : ℝ) (ha : 0≤a) (hM : 0<M)
    (hN : N≤M) (hH : 0<H) (hq : 0<q) (hw : 0≤w) (hw1 : w≤1)
    (hshift : (H:ℝ)≤M*w^(2^r)) (hnear : 2*(q:ℝ)≤H*w^(2^r))
    (hleaf : ∀ s : List ℕ, s.length=r → (∀ h ∈ s, q≤h ∧ h<H) → ∀ t≤r*H,
      ∃ lo hi : ℝ, 0<lo ∧ hi≤1/2 ∧
      lo ≤ a*lowerKernel (1::s) [0] (M+t) N 0- |b| *upperKernel (1::s) [0,0] (M+t) ∧
      a*upperKernel (1::s) [0] (M+t)+ |b| *upperKernel (1::s) [0,0] (M+t) ≤ hi ∧
      0≤a*lowerKernel (1::1::s) [0] (M+t) N 0- |b| *upperKernel (1::1::s) [0,0] (M+t) ∧
      2/(4*lo)+(2*Real.pi)/(4*lo)^2*hi ≤ M*w^(2^r)) :
    ‖∑ j ∈ range N, wave (-(a/((M:ℝ)+j)+b/((M:ℝ)+j)^2))‖ ≤ 5*M*w := by
  let f := fun x => a*kernel [0] x+b*kernel [0,0] x
  have hi := iterate_differences f (-1) N H q hH hq ((M:ℝ)*w^(2^r)) (by positivity)
    r M [] (by
      intro s hs hp t ht
      obtain ⟨lo,hi,hlo,hhi,h₁,h₂,h₃,hE⟩ := hleaf s hs hp t ht
      simp only [List.append_nil]
      exact (mixed_oscillation s (M+t) N (by omega) a b lo hi ha hlo hhi h₁ h₂ h₃).trans hE)
  have bound := hi.trans (iteration_rate N H q M _ (by exact_mod_cast hN) hH
    (by positivity) r w hw hw1 hshift hnear le_rfl)
  convert bound using 2
  apply sum_congr rfl
  intro j _
  unfold diffWave
  congr 1
  simp [f,kernel,difference,div_eq_mul_inv,pow_two]

#print axioms mixed_test
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.PhaseSum
open Finset
noncomputable section
theorem first_difference_test (f d : ℕ → ℝ) (N : ℕ) (rho : ℝ) (hrho : 0 < rho)
    (hf : ∀ j < N, f (j+1)=f j+d j)
    (hm : ∀ j < N, d (j+1) ≤ d j)
    (hd : ∀ j ≤ N, rho ≤ d j ∧ d j ≤ 1/2) :
    ‖∑ j ∈ range N, wave (f j)‖ ≤ (1/2+Real.pi/8)/rho := by
  let z := fun j => wave (f j)
  let a := fun j => wave (d j)-1
  let u := fun j => (a j)⁻¹
  have ha (j : ℕ) (hj : j ≤ N) : 4*rho ≤ ‖a j‖ :=
    (by linarith [(hd j hj).1] : 4*rho ≤ 4*d j).trans (chord_lower (hrho.le.trans (hd j hj).1) (hd j hj).2)
  have hne (j : ℕ) (hj : j ≤ N) : a j ≠ 0 := by
    have hh := ha j hj
    intro he; rw [he,norm_zero] at hh; linarith
  have hu (j : ℕ) (hj : j ≤ N) : ‖u j‖ ≤ 1/(4*rho) := by
    rw [show ‖u j‖=‖a j‖⁻¹ by simp [u],inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (ha j hj)
  have hstep (j : ℕ) (hj : j < N) :
      z j = (z (j+1)*u (j+1)-z j*u j) - z (j+1)*(u (j+1)-u j) := by
    have hz : z (j+1)=z j*wave (d j) := by dsimp [z]; rw [hf j hj,wave_add]
    rw [hz]
    calc
      _ = z j*(a j*(a j)⁻¹) := by rw [mul_inv_cancel₀ (hne j hj.le), mul_one]
      _ = _ := by dsimp [u,a]; ring
  have hpos (j:ℕ) (hj:j≤N) : 0<d j := hrho.trans_le (hd j hj).1
  have hv (j : ℕ) (hj : j < N) :
      ‖z (j+1)*(u (j+1)-u j)‖ ≤ (Real.pi/8)*((d (j+1))⁻¹-(d j)⁻¹) := by
    rw [norm_mul,wave_norm,one_mul,show ‖u (j+1)-u j‖=‖a j-a (j+1)‖/(‖a (j+1)‖*‖a j‖)
      from inverse_step (hne _ hj) (hne _ hj.le)]
    have he : a j-a (j+1)=wave (d j)-wave (d (j+1)) := by dsimp [a]; ring
    rw [he]
    have htop := chord_upper (d j) (d (j+1))
    rw [abs_of_nonneg (sub_nonneg.mpr (hm j hj))] at htop
    have hp := hpos j hj.le
    have hp' := hpos (j+1) hj
    have hden : (4*d (j+1))*(4*d j) ≤ ‖a (j+1)‖*‖a j‖ :=
      mul_le_mul (chord_lower hp'.le (hd _ hj).2) (chord_lower hp.le (hd _ hj.le).2)
        (by positivity) (norm_nonneg _)
    calc
      _ ≤ (2*Real.pi*(d j-d (j+1)))/((4*d (j+1))*(4*d j)) :=
        div_le_div₀ ((norm_nonneg _).trans htop) htop (by positivity) hden
      _ = _ := by field_simp <;> ring
  have htel (g : ℕ → ℂ) : ∑ j ∈ range N, (g (j+1)-g j)=g N-g 0 := sum_range_sub ..
  have hdTel : ∑ j ∈ range N, ((d (j+1))⁻¹-(d j)⁻¹)=(d N)⁻¹-(d 0)⁻¹ :=
    sum_range_sub (fun j => (d j)⁻¹) _
  calc
    _ = ‖(z N*u N-z 0*u 0)-∑ j ∈ range N, z (j+1)*(u (j+1)-u j)‖ := by
      congr 1
      calc
        _ = ∑ j ∈ range N, ((z (j+1)*u (j+1)-z j*u j)-z (j+1)*(u (j+1)-u j)) :=
          sum_congr rfl fun j hj => hstep j (mem_range.mp hj)
        _ = _ := by rw [sum_sub_distrib,htel (fun j => z j*u j)]
    _ ≤ ‖z N*u N‖+‖z 0*u 0‖+∑ j ∈ range N, ‖z (j+1)*(u (j+1)-u j)‖ := by
      exact (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) (norm_sum_le ..))
    _ ≤ 2/(4*rho)+(Real.pi/8)*((d N)⁻¹-(d 0)⁻¹) := by
      rw [norm_mul, norm_mul, wave_norm,wave_norm,one_mul,one_mul]
      have hh := sum_le_sum (s:=range N) (fun j hj => hv j (mem_range.mp hj))
      rw [← mul_sum,hdTel] at hh
      apply add_le_add _ hh
      calc
        _ ≤ 1/(4*rho)+1/(4*rho) := add_le_add (hu N le_rfl) (hu 0 (Nat.zero_le _))
        _ = _ := by ring

    _ ≤ 2/(4*rho)+(Real.pi/8)*rho⁻¹ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sub_le_self _ (inv_nonneg.mpr (hpos 0 (Nat.zero_le _)).le)).trans
        (inv_anti₀ hrho (hd N le_rfl).1)
    _ = _ := by field_simp <;> ring

#print axioms first_difference_test
end
end AsalSecim.PhaseSum

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section
theorem mixed_sharp (s : List ℕ) (M N : ℕ) (hM : 0<M)
    (a b lo hi : ℝ) (ha : 0≤a) (hlo : 0<lo) (hhi : hi≤1/2)
    (hfirst : lo ≤ a*lowerKernel (1::s) [0] M N 0- |b| *upperKernel (1::s) [0,0] M)
    (hup : a*upperKernel (1::s) [0] M+ |b| *upperKernel (1::s) [0,0] M ≤ hi)
    (hsecond : 0≤a*lowerKernel (1::1::s) [0] M N 0- |b| *upperKernel (1::1::s) [0,0] M) :
    ‖∑ j ∈ range N, diffWave (fun x => a*kernel [0] x+b*kernel [0,0] x) (-1) s M j‖ ≤
      (1/2+Real.pi/8)/lo := by
  let f := fun x => a*kernel [0] x+b*kernel [0,0] x
  let d := fun j : ℕ => difference (1::s) f ((M:ℝ)+j)
  have hs (j : ℕ) : (M:ℝ)+(j+1:ℕ)=((M:ℝ)+j)+1 := by push_cast; ring
  have hd (j : ℕ) (hj : j≤N) : lo≤d j ∧ d j≤hi := by
    have hh := mixed_increment_bounds (1::s) M N j hM hj a b ha
    exact ⟨hfirst.trans hh.1,hh.2.trans hup⟩
  have hmon (j : ℕ) (hj : j<N) : d (j+1)≤d j := by
    have p := hsecond.trans (mixed_increment_bounds (1::1::s) M N j hM hj.le a b ha).1
    dsimp only [d]; rw [hs]
    exact sub_nonneg.mp (by simpa only [difference, Nat.cast_one, f] using p)
  have H := first_difference_test (fun j:ℕ => -difference s f ((M:ℝ)+j)) d N lo hlo
    (by intro j hj; simp only [hs,d,difference,Nat.cast_one]; ring) hmon
    (fun j hj => ⟨(hd j hj).1,(hd j hj).2.trans hhi⟩)
  simp only [diffWave,neg_one_mul]
  exact H

theorem mixed_test_sharp (N M H q r : ℕ) (a b w : ℝ) (ha : 0≤a) (hM : 0<M)
    (hN : N≤M) (hH : 0<H) (hq : 0<q) (hw : 0≤w) (hw1 : w≤1)
    (hshift : (H:ℝ)≤M*w^(2^r)) (hnear : 2*(q:ℝ)≤H*w^(2^r))
    (hleaf : ∀ s : List ℕ, s.length=r → (∀ h ∈ s, q≤h ∧ h<H) → ∀ t≤r*H,
      ∃ lo hi : ℝ, 0<lo ∧ hi≤1/2 ∧
      lo ≤ a*lowerKernel (1::s) [0] (M+t) N 0- |b| *upperKernel (1::s) [0,0] (M+t) ∧
      a*upperKernel (1::s) [0] (M+t)+ |b| *upperKernel (1::s) [0,0] (M+t) ≤ hi ∧
      0≤a*lowerKernel (1::1::s) [0] (M+t) N 0- |b| *upperKernel (1::1::s) [0,0] (M+t) ∧
      (1/2+Real.pi/8)/lo ≤ M*w^(2^r)) :
    ‖∑ j ∈ range N, wave (-(a/((M:ℝ)+j)+b/((M:ℝ)+j)^2))‖ ≤ 5*M*w := by
  let f := fun x => a*kernel [0] x+b*kernel [0,0] x
  have hi := iterate_differences f (-1) N H q hH hq ((M:ℝ)*w^(2^r)) (by positivity)
    r M [] (by
      intro s hs hp t ht
      obtain ⟨lo,hi,hlo,hhi,h₁,h₂,h₃,hE⟩ := hleaf s hs hp t ht
      simp only [List.append_nil]
      exact (mixed_sharp s (M+t) N (by omega) a b lo hi ha hlo hhi h₁ h₂ h₃).trans hE)
  have bound := hi.trans (iteration_rate N H q M _ (by exact_mod_cast hN) hH
    (by positivity) r w hw hw1 hshift hnear le_rfl)
  convert bound using 2
  apply sum_congr rfl
  intro j _
  unfold diffWave
  congr 1
  simp [f,kernel,difference,div_eq_mul_inv,pow_two]


#print axioms mixed_test_sharp
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
noncomputable section

def baseSize (s : List ℕ) (M : ℝ) : ℝ :=
  (s.prod:ℝ)*s.length.factorial*M⁻¹^(s.length+1)

theorem asc_two (k : ℕ) : (2:ℕ).ascFactorial k=(k+1)*k.factorial := by
  have hh := Nat.succ_ascFactorial 1 k
  simpa [Nat.one_ascFactorial,Nat.add_comm] using hh

theorem first_upper (s : List ℕ) (M : ℕ) : upperKernel s [0] M = baseSize s M := by
  simp [upperKernel,baseSize,Nat.one_ascFactorial,Nat.add_comm]

theorem second_upper (s : List ℕ) (M : ℕ) :
    upperKernel s [0,0] M = ((s.length:ℝ)+1)*(M:ℝ)⁻¹*baseSize s M := by
  simp only [upperKernel,baseSize,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_mul]
  rw [show (Nat.succ (Nat.succ 0)).ascFactorial s.length = (s.length+1)*s.length.factorial from asc_two _]
  push_cast
  rw [show 2+s.length=(s.length+1)+1 by omega,pow_succ]
  ring

theorem base_nonneg (s : List ℕ) (M : ℝ) (hM : 0≤M) : 0 ≤ baseSize s M := by
  dsimp [baseSize]; positivity

theorem base_decreases (s : List ℕ) (x y : ℝ) (hx : 0<x) (hxy : x≤y) :
    baseSize s y ≤ baseSize s x := by
  unfold baseSize
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hx.le.trans hxy)) (inv_anti₀ hx hxy) _

theorem dyadic_kernel_bounds (s : List ℕ) (M N t : ℕ) (D : ℝ) (hM : 0<M)
    (hD : (M+t:ℕ)+ (N:ℝ)+(s.sum:ℝ) ≤ D*M) :
    D⁻¹^(s.length+1)*baseSize s M ≤ lowerKernel s [0] (M+t) N 0 ∧
    upperKernel s [0] (M+t) ≤ baseSize s M ∧
    upperKernel s [0,0] (M+t) ≤ ((s.length:ℝ)+1)*(M:ℝ)⁻¹*baseSize s M := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hh : (M:ℝ)≤(M+t:ℕ) := by exact_mod_cast Nat.le_add_right M t
  have hp : (0:ℝ)<(M+t:ℕ)+ (N:ℝ)+(s.sum:ℝ) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hm.trans_le hh) (Nat.cast_nonneg N)) (Nat.cast_nonneg s.sum)
  have hl : D⁻¹^(s.length+1)*baseSize s M = baseSize s (D*M) := by
    simp only [baseSize,mul_inv_rev,mul_pow]; ring
  have hu := base_decreases s _ _ hm hh
  constructor
  · rw [hl]
    apply (base_decreases s _ _ hp hD).trans_eq
    simp [baseSize,lowerKernel,Nat.one_ascFactorial,Nat.add_comm]
  · constructor
    · rwa [first_upper]
    · rw [second_upper]
      apply mul_le_mul _ hu (base_nonneg _ _ (hm.le.trans hh)) (by positivity)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hm hh) (by positivity)

#print axioms dyadic_kernel_bounds
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

def scale (r h : ℕ) (M : ℝ) : ℝ :=
  (h:ℝ)^r*((r+1).factorial:ℝ)*M⁻¹^(r+2)

theorem list_shift_bounds (s : List ℕ) (q H : ℕ) (hs : ∀ h∈s, q≤h ∧ h≤H) :
    q^s.length≤ s.prod ∧ s.prod≤H^s.length ∧ s.sum≤ s.length*H := by
  induction s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ha'⟩ := hs a (by simp)
    obtain ⟨h1,h2,h3⟩ := ih (fun h hh => hs h (by simp [hh]))
    simp only [List.length_cons,List.prod_cons,List.sum_cons,pow_succ',Nat.succ_mul]
    exact ⟨Nat.mul_le_mul ha h1,Nat.mul_le_mul ha' h2,by omega⟩

theorem scale_bounds (s : List ℕ) (q H : ℕ) (M : ℝ) (hM : 0≤M)
    (hs : ∀ h∈s, q≤h ∧ h≤H) :
    scale s.length q M ≤ baseSize (1::s) M ∧ baseSize (1::s) M ≤ scale s.length H M := by
  obtain ⟨h1,h2,_⟩ := list_shift_bounds s q H hs
  simp only [scale,baseSize,List.length_cons,List.prod_cons,one_mul]
  constructor
  · gcongr; exact_mod_cast h1
  · gcongr; exact_mod_cast h2

theorem perturb_bounds (s : List ℕ) (M N t : ℕ) (a b : ℝ) (hM : 0<M)
    (ha : 0≤a) (hD : (M+t:ℕ)+(N:ℝ)+(s.sum:ℝ)≤4*M)
    (hdom : |b| *((s.length:ℝ)+1)*(M:ℝ)⁻¹ ≤ a/2*(4:ℝ)⁻¹^(s.length+1)) :
    (a/2*(4:ℝ)⁻¹^(s.length+1))*baseSize s M ≤
      a*lowerKernel s [0] (M+t) N 0 - |b| *upperKernel s [0,0] (M+t) ∧
    a*upperKernel s [0] (M+t)+ |b| *upperKernel s [0,0] (M+t) ≤ 2*a*baseSize s M := by
  obtain ⟨hl,hu,h₂⟩ := dyadic_kernel_bounds s M N t 4 hM hD
  have hnn := base_nonneg s M (Nat.cast_nonneg _)
  have hb : |b| *upperKernel s [0,0] (M+t) ≤
      (a/2*(4:ℝ)⁻¹^(s.length+1))*baseSize s M := by
    calc
      _ ≤ |b| *(((s.length:ℝ)+1)*(M:ℝ)⁻¹*baseSize s M) := mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
      _ = (|b| *((s.length:ℝ)+1)*(M:ℝ)⁻¹)*baseSize s M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdom hnn
  have hpow : (4:ℝ)⁻¹^(s.length+1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hminor : (a/2*(4:ℝ)⁻¹^(s.length+1))*baseSize s M ≤ a*baseSize s M := by
    apply mul_le_mul_of_nonneg_right _ hnn
    nlinarith [mul_le_mul_of_nonneg_left hpow ha]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl ha]
  · linarith [mul_le_mul_of_nonneg_left hu ha]

/-- A finite, parameter-explicit mixed reciprocal test; only arithmetic
conditions on M,N,H,q,r,a,b remain. -/
theorem explicit_test (N M H q r : ℕ) (a b w : ℝ) (ha : 0<a) (hM : 0<M)
    (hN : N≤M) (hH : 0<H) (hq : 0<q) (hw : 0≤w) (hw1 : w≤1)
    (hgeom : r*H+1≤M) (hshift : (H:ℝ)≤M*w^(2^r)) (hnear : 2*(q:ℝ)≤H*w^(2^r))
    (hdom : |b| *((r:ℝ)+3)*(M:ℝ)⁻¹ ≤ a/2*(4:ℝ)⁻¹^(r+3))
    (hupper : 2*a*scale r H M≤1/2)
    (hsave : (1/2+Real.pi/8)/(a/2*(4:ℝ)⁻¹^(r+2)*scale r q M) ≤ M*w^(2^r)) :
    ‖∑ j ∈ range N, wave (-(a/((M:ℝ)+j)+b/((M:ℝ)+j)^2))‖ ≤ 5*M*w := by
  apply mixed_test_sharp N M H q r a b w ha.le hM hN hH hq hw hw1 hshift hnear
  intro s hh hs t ht
  have hs' : ∀ h ∈ s, q≤h ∧ h≤H := fun h hp => ⟨(hs h hp).1,(hs h hp).2.le⟩
  have Hsum := (list_shift_bounds s q H hs').2.2
  rw [hh] at Hsum
  have geom₁ : (M+t:ℕ)+(N:ℝ)+((1::s).sum:ℝ)≤4*M := by
    exact_mod_cast (show M+t+N+(1::s).sum≤4*M by simp only [List.sum_cons]; omega)
  have geom₂ : (M+t:ℕ)+(N:ℝ)+((1::1::s).sum:ℝ)≤4*M := by
    exact_mod_cast (show M+t+N+(1::1::s).sum≤4*M by simp only [List.sum_cons]; omega)
  have dom₂ : |b| *(((1::1::s).length:ℝ)+1)*(M:ℝ)⁻¹ ≤ a/2*(4:ℝ)⁻¹^((1::1::s).length+1) := by
    convert hdom using 1 <;> simp [hh,Nat.cast_add] <;> ring_nf <;> simp
  have dom₁ : |b| *(((1::s).length:ℝ)+1)*(M:ℝ)⁻¹ ≤ a/2*(4:ℝ)⁻¹^((1::s).length+1) := by
    simp only [List.length_cons,hh,Nat.cast_add_one]
    calc
      _ ≤ |b| *((r:ℝ)+3)*(M:ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg b); linarith
      _ ≤ _ := hdom
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  obtain ⟨h₁,h₂⟩ := perturb_bounds (1::s) M N t a b hM ha.le geom₁ dom₁
  have h₃ := (perturb_bounds (1::1::s) M N t a b hM ha.le geom₂ dom₂).1
  obtain ⟨hl,hu⟩ := scale_bounds s q H M (Nat.cast_nonneg _) hs'
  rw [hh] at hl hu
  simp only [List.length_cons,hh] at h₁
  refine ⟨a/2*(4:ℝ)⁻¹^(r+2)*scale r q M,2*a*scale r H M,?_,hupper,?_,?_,?_,hsave⟩
  · unfold scale; positivity
  · exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans h₁
  · exact h₂.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  · apply le_trans _ h₃
    exact mul_nonneg (by positivity) (base_nonneg _ _ (Nat.cast_nonneg _))

#print axioms explicit_test
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

def realScale (r : ℕ) (h M : ℝ) : ℝ := h^r*((r+1).factorial:ℝ)*M⁻¹^(r+2)

theorem realScale_monotone (r : ℕ) {x y M : ℝ} (hx : 0≤x) (hxy : x≤y) (hM : 0≤M) :
    realScale r x M ≤ realScale r y M := by
  unfold realScale; gcongr

theorem floor_half {x : ℝ} (hx : 2≤x) : x/2≤(⌊x⌋₊:ℝ) := by
  linarith [Nat.lt_floor_add_one x]

/-- The shifts are rounded here, so neither an integral tuning parameter
nor a continuous bound on the integer rounding error is an extra input. -/
theorem real_shift_test (N M r : ℕ) (a b w T : ℝ) (ha : 0<a) (hM : 0<M) (hN : N≤M)
    (hw : 0<w) (hw1 : w≤1) (hT : 0<T) (hlarge : 8≤T*w^(2^r))
    (hgeom : (r:ℝ)*T+1≤M) (hshift : T≤M*w^(2^r))
    (hdom : |b| *((r:ℝ)+3)*(M:ℝ)⁻¹ ≤ a/2*(4:ℝ)⁻¹^(r+3))
    (hupper : 2*a*realScale r T M≤1/2)
    (hsave : (1/2+Real.pi/8)/(a/2*(4:ℝ)⁻¹^(r+2)*realScale r (T*w^(2^r)/8) M) ≤ M*w^(2^r)) :
    ‖∑ j ∈ range N, wave (-(a/((M:ℝ)+j)+b/((M:ℝ)+j)^2))‖ ≤ 5*M*w := by
  let v := w^(2^r)
  have hv : 0<v := by dsimp [v]; positivity
  have hv1 : v≤1 := pow_le_one₀ hw.le hw1
  let H := ⌊T⌋₊
  let q := ⌊(H:ℝ)*v/2⌋₊
  have hTv : T*v≤T := mul_le_of_le_one_right hT.le hv1
  have Hlo : T/2≤(H:ℝ) := floor_half (by dsimp [v] at hTv; linarith)
  have Hup : (H:ℝ)≤T := Nat.floor_le hT.le
  have Hg : 0<H := by exact_mod_cast (by linarith : (0:ℝ)<H)
  have hAB : T*v/2≤(H:ℝ)*v := by linarith [mul_le_mul_of_nonneg_right Hlo hv.le]
  have hB : 2≤(H:ℝ)*v/2 := by change 8≤T*v at hlarge; linarith
  have qlo : T*v/8≤(q:ℝ) := by
    have hh := floor_half hB
    change (H:ℝ)*v/2/2 ≤ (q:ℝ) at hh
    linarith
  have qup : (q:ℝ)≤(H:ℝ)*v/2 := Nat.floor_le (by positivity)
  have qg : 0<q := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0<T*v/8) qlo)
  apply explicit_test N M H q r a b w ha hM hN Hg qg hw.le hw1 _ (Hup.trans hshift) _ hdom
  · apply le_trans _ hupper
    exact mul_le_mul_of_nonneg_left (realScale_monotone r (Nat.cast_nonneg H) Hup (Nat.cast_nonneg M)) (by positivity)
  · apply le_trans _ hsave
    apply div_le_div_of_nonneg_left (by positivity) _ _
    · unfold realScale; positivity
    · exact mul_le_mul_of_nonneg_left (realScale_monotone r (by positivity) qlo (Nat.cast_nonneg M)) (by positivity)
  · exact_mod_cast (show (r:ℝ)*H+1 ≤ M by
      linarith [mul_le_mul_of_nonneg_left Hup (Nat.cast_nonneg r : (0:ℝ)≤r)])
  · change 2*(q:ℝ) ≤ H*v
    linarith

#print axioms real_shift_test
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

theorem scale_rescale (r : ℕ) (T v M : ℝ) :
    realScale r (T*v/8) M=realScale r T M*(v/8)^r := by
  rw [show T*v/8=T*(v/8) by ring]
  simp only [realScale,mul_pow]; ring

/-- Choose the real shift by the intermediate value theorem; only the
range of the leading coefficient and the size of the perturbation matter. -/
theorem tuning_test (N M r : ℕ) (a b w L U Z : ℝ) (ha : 0<a) (hM : 0<M) (hN : N≤M)
    (hw : 0<w) (hw1 : w≤1) (hL : 0<L) (hLU : L≤U)
    (hlarge : 8≤L*w^(2^r)) (hgeom : (r:ℝ)*U+1≤M) (hshift : U≤M*w^(2^r))
    (hdom : |b| *((r:ℝ)+3)*(M:ℝ)⁻¹ ≤ a/2*(4:ℝ)⁻¹^(r+3))
    (hlo : a*realScale r L M≤Z) (hhi : Z≤a*realScale r U M) (hZ : 2*Z≤1/2)
    (hsave : (1/2+Real.pi/8)/(Z/2*(4:ℝ)⁻¹^(r+2)*(w^(2^r)/8)^r) ≤ M*w^(2^r)) :
    ‖∑ j ∈ range N, wave (-(a/((M:ℝ)+j)+b/((M:ℝ)+j)^2))‖ ≤ 5*M*w := by
  have hc : ContinuousOn (fun x:ℝ => a*realScale r x M) (Set.Icc L U) := by
    unfold realScale; fun_prop
  obtain ⟨T,⟨hLT,hTU⟩,hT⟩ := intermediate_value_Icc hLU hc (show Z ∈ Set.Icc _ _ from ⟨hlo,hhi⟩)
  change a*realScale r T M=Z at hT
  apply real_shift_test N M r a b w T ha hM hN hw hw1 (hL.trans_le hLT)
    (hlarge.trans (mul_le_mul_of_nonneg_right hLT (by positivity))) _ (hTU.trans hshift) hdom
  · calc
      _ = 2*(a*realScale r T M) := by ring
      _ = 2*Z := by rw [hT]
      _ ≤ _ := hZ
  · rwa [scale_rescale,show a/2*(4:ℝ)⁻¹^(r+2)*(realScale r T M*(w^(2^r)/8)^r) =
        (a*realScale r T M)/2*(4:ℝ)⁻¹^(r+2)*(w^(2^r)/8)^r by ring,hT]
  · exact (add_le_add (mul_le_mul_of_nonneg_left hTU (Nat.cast_nonneg r)) le_rfl).trans hgeom

#print axioms tuning_test
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology
noncomputable section

def mon (x c e : ℝ) := c*x^e

theorem mon_mul (x c d e f : ℝ) (hx : 0<x) :
    mon x c e*mon x d f=mon x (c*d) (e+f) := by
  simp only [mon,Real.rpow_add hx]; ring

theorem mon_pw (x c e : ℝ) (n : ℕ) (hx : 0<x) :
    (mon x c e)^n = mon x (c^n) (e*n) := by
  simp only [mon,mul_pow,Real.rpow_mul_natCast hx.le]

theorem mon_event (a b c d : ℝ) (hab : a<b) (hd : 0<d) :
    ∀ᶠ M : ℕ in atTop, mon M c a ≤ mon M d b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M:ℕ => (M:ℝ)) atTop atTop)
  filter_upwards [h.eventually (eventually_ge_atTop (c/d)),eventually_ge_atTop 1] with M hh hm
  have hx : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  change c/d ≤ (M:ℝ)^(b-a) at hh
  have hh' := (div_le_iff₀ hd).mp hh
  have hr : (M:ℝ)^b=(M:ℝ)^(b-a)*(M:ℝ)^a := by rw [←Real.rpow_add hx]; congr 1; ring
  simp only [mon,hr]; nlinarith [mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hx.le a)]

theorem mon_scale (x c e : ℝ) (r : ℕ) (hx : 0<x) :
    realScale r (mon x c e) x =
      mon x (c^r*(r+1).factorial) (e*r-(r+2)) := by
  rw [realScale,mon_pw _ _ _ _ hx]
  simp only [mon]
  rw [show e*r-((r:ℝ)+2)=e*r+(-((r:ℝ)+2)) by ring,Real.rpow_add hx,Real.rpow_neg hx.le,
    show (r:ℝ)+2=((r+2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,inv_pow]
  ring

/-- A power saving uniform in the length, the frequency scale, and the
sign of a smaller quadratic reciprocal perturbation. -/
theorem polynomial_window (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (N : ℕ) (a b : ℝ), N≤M →
      (M:ℝ)^(1+δ)≤a → a≤(M:ℝ)^((r:ℝ)+1) → |b|≤a*(M:ℝ)^(1-δ) →
      ‖∑ j ∈ range N, wave (-(a/((M:ℝ)+j)+b/((M:ℝ)+j)^2))‖ ≤
        5*M*(M:ℝ)^(-κ/(2^r:ℕ)) := by
  let u : ℝ := 1/(2*((r:ℝ)+1))
  let R := κ*((r:ℝ)+2)-1
  have hu : 0<u := by dsimp [u]; positivity
  have hu1 : u≤1 := by dsimp [u]; apply (div_le_iff₀ (by positivity)).mpr; linarith [(Nat.cast_nonneg r : (0:ℝ)≤r)]
  have hδ : 0<δ := lt_trans (by positivity) hgap
  have hg₁ : κ<1-κ := by nlinarith [mul_nonneg hκ.le (Nat.cast_nonneg r : (0:ℝ)≤r)]
  have hg₂ : ((r:ℝ)+1)+(κ*r-(r+2))<R := by dsimp [R]; linarith
  have hg₃ : R<(1+δ)+((1-κ)*r-(r+2)) := by dsimp [R]; linarith
  have hg₄ : R<0 := by dsimp [R]; linarith
  have hrn : (0:ℝ)<(2^r:ℕ) := by positivity
  let C : ℝ := 1/2*(4:ℝ)⁻¹^(r+2)*((1:ℝ)/8)^r
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [eventually_ge_atTop 2,
    mon_event κ (1-κ) 8 u hg₁ hu,
    mon_event _ R (1*(8^r*((r+1).factorial:ℝ))) 1 hg₂ zero_lt_one,
    mon_event R _ 1 (1*(u^r*((r+1).factorial:ℝ))) hg₃ (by positivity),
    mon_event R 0 2 (1/2) hg₄ (by norm_num),
    mon_event (-δ) 0 ((r:ℝ)+3) ((1/2)*(4:ℝ)⁻¹^(r+3)) (by linarith) (by positivity),
    mon_event 0 κ (1/2+Real.pi/8) C hκ hC] with M hM hLU hl hupp hZ hpert hs
  intro N a b hN ha haa hb
  let x := (M:ℝ)
  have hx2 : 2≤x := by dsimp [x]; exact_mod_cast hM
  have hx : 0<x := by linarith
  have hw : 0<x^(-κ/(2^r:ℕ)) := Real.rpow_pos_of_pos hx _
  have hw1 : x^(-κ/(2^r:ℕ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hrn.le)
  have hv : (x^(-κ/(2^r:ℕ)))^(2^r:ℕ)=x^(-κ) := by
    rw [←Real.rpow_mul_natCast hx.le]; congr 1; field_simp
  have ha' : 0<a := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) ha
  have hxu : x*x^(-κ) = x^(1-κ) := by rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]
  have hxp : x^κ*x^(-κ)=1 := by rw [←Real.rpow_add hx]; simp
  apply tuning_test N M r a b _ (mon x 8 κ) (mon x u (1-κ)) (mon x 1 R)
    ha' (by omega) hN hw hw1 (by dsimp [mon]; positivity) hLU
  · rw [hv]; dsimp only [mon]; linarith only [congrArg (fun y:ℝ => 8*y) hxp] <;> nlinarith [hxp]
  · have hl' : x^(1-κ)≤x := by
      rw [←hxu]; exact mul_le_of_le_one_right hx.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    have hconst : (r:ℝ)*u≤1/2 := by
      dsimp [u]; rw [mul_one_div,div_le_iff₀ (by positivity)]
      linarith
    change (r:ℝ)*(u*x^(1-κ))+1≤x
    nlinarith [mul_le_mul_of_nonneg_left hl' (mul_nonneg (Nat.cast_nonneg r) hu.le),
      mul_le_mul_of_nonneg_right hconst hx.le]
  · rw [hv]; change u*x^(1-κ)≤x*x^(-κ); rw [hxu]; exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) hu1
  · have hp : x^(1-δ)*x⁻¹=x^(-δ) := by rw [←Real.rpow_neg_one,←Real.rpow_add hx]; congr 1; ring
    have hp' : (r+3:ℝ)*x^(-δ) ≤ 1/2*(4:ℝ)⁻¹^(r+3) := by simpa [mon] using hpert
    calc
      _ ≤ (a*x^(1-δ))*((r:ℝ)+3)*x⁻¹ := by gcongr
      _ = a*(((r:ℝ)+3)*x^(-δ)) := by rw [←hp]; ring
      _ ≤ a*(1/2*(4:ℝ)⁻¹^(r+3)) := mul_le_mul_of_nonneg_left hp' ha'.le
      _ = _ := by ring
  · apply (mul_le_mul_of_nonneg_right haa (by unfold realScale mon; positivity)).trans
    rw [mon_scale _ _ _ _ hx]
    rw [←mon_mul _ _ _ _ _ hx] at hl
    simpa only [mon,one_mul] using hl
  · apply hupp.trans _
    rw [←mon_mul _ _ _ _ _ hx,←mon_scale _ _ _ _ hx]
    apply mul_le_mul_of_nonneg_right _ (by unfold realScale mon; positivity)
    simpa [mon] using ha
  · simpa [mon] using hZ
  · rw [hv]; change (1/2+Real.pi/8)/(_*_*_) ≤ x*x^(-κ)
    apply (div_le_iff₀ (by dsimp [mon]; positivity)).mpr
    have he : x*x^(-κ)*(mon x 1 R/2*(4:ℝ)⁻¹^(r+2)*(x^(-κ)/8)^r) = mon x C κ := by
      rw [hxu,div_pow,←Real.rpow_mul_natCast hx.le]
      simp only [mon,one_mul,C]
      have hp : x^(1-κ)*x^R*x^(-κ*(r:ℝ))=x^κ := by
        rw [←Real.rpow_add hx,←Real.rpow_add hx]; congr 1; dsimp [R]; ring
      rw [←hp]; ring_nf <;> norm_num
    rw [he]; simpa [mon] using hs

#print axioms polynomial_window
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology ComplexConjugate
noncomputable section

def monoPhase (a b : ℝ) (M j : ℕ) :=
  wave (-(a/((M:ℝ)+j)+b/((M:ℝ)+j)^2))

def kernelPair (X Y u v : ℝ) : ℝ×ℝ :=
  (X*(v-u)/(u*v),Y*(v-u)*(v+u)/(u*v)^2)

theorem wave_product (X Y u v : ℝ) (hu : 0<u) (hv : 0<v) (M j : ℕ) (hM : 0<M) :
    monoPhase (X/u) (Y/u^2) M j * conj (monoPhase (X/v) (Y/v^2) M j) =
      monoPhase (kernelPair X Y u v).1 (kernelPair X Y u v).2 M j := by
  unfold monoPhase kernelPair
  rw [wave_conj,←wave_add]
  congr 1
  have hx : (0:ℝ)<(M:ℝ)+j := by positivity
  field_simp; ring

theorem window_pair_bounds (X Y Q u v gap : ℝ)
    (hX : 0<X) (hQ : 0<Q) (hgap : 0<gap) (h₁ : Q≤u) (h₂ : u+gap≤v) (h₃ : v≤2*Q) :
    X*gap/(4*Q^2) ≤ (kernelPair X Y u v).1 ∧ (kernelPair X Y u v).1 ≤ X/Q ∧
      |(kernelPair X Y u v).2| ≤ (kernelPair X Y u v).1*(2*|Y|/(X*Q)) := by
  have hu := hQ.trans_le h₁
  have huv : u<v := by linarith
  have hv := hu.trans huv
  have hG : 0<v-u := sub_pos.mpr huv
  have hden := mul_pos hu hv
  have hu' : u≤2*Q := huv.le.trans h₃
  unfold kernelPair
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply div_le_div₀ (by positivity) (by gcongr; linarith) hden _
    calc
      _ ≤ (2*Q)*(2*Q) := mul_le_mul hu' h₃ hv.le (by positivity)
      _ = _ := by ring
  · apply (div_le_div_iff₀ hden hQ).mpr
    calc
      _ ≤ X*v*u := by gcongr <;> linarith
      _ = _ := by ring
  · rw [abs_div,abs_mul,abs_mul,abs_of_pos hG,abs_of_pos (add_pos hv hu),abs_of_pos (sq_pos_of_pos hden)]
    have hs : Q*(v+u)≤2*(u*v) := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hv.le,
        mul_le_mul_of_nonneg_right (h₁.trans huv.le) hu.le]
    have hmul := mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg Y) hG.le)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hmul) (mul_nonneg hX.le (mul_nonneg hu.le hv.le))]

theorem oscillating_subwindow (f : ℕ→ℂ) (M l r : ℕ) (B : ℝ)
    (h : ∀ t≤M, ‖∑ j∈range t, f j‖≤B) :
    ‖∑ j ∈ range M, (if l≤j ∧ j<r then f j else 0)‖ ≤ 2*B := by
  classical
  let e := min r M
  let b := min l e
  have hb : b≤e := min_le_right _ _
  have he : e≤M := min_le_right _ _
  have hs : (range M).filter (fun j => l≤j ∧ j<r)=Ico b e := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,b,e]
    omega
  rw [←sum_filter,hs, sum_Ico_eq_sub _ hb]
  exact (norm_sub_le ..).trans (by linarith [h e he,h b (hb.trans he)])

#print axioms window_pair_bounds
#print axioms oscillating_subwindow
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology ComplexConjugate
noncomputable section

def bandWave (X Y : ℝ) (Q M : ℕ) (l e : ℕ→ℕ) (d j : ℕ) : ℂ :=
  if l d≤j ∧ j<e d then monoPhase (X/((Q:ℝ)+d)) (Y/((Q:ℝ)+d)^2) M j else 0

/-- The input/output endpoints for each row of the rectangle can vary with
the row index. This includes both boundaries of a product interval. -/
theorem uniform_type_two (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (Q q : ℕ) (X Y : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ),
      0<Q → 0<q → 0<X →
      (M:ℝ)^(1+δ)≤X*q/(4*(Q:ℝ)^2) → X/Q≤(M:ℝ)^((r:ℝ)+1) →
      2*|Y|/(X*Q)≤(M:ℝ)^(1-δ) →
      (∀ d∈range Q, ‖a d‖≤1) → (∀ j∈range M, ‖b j‖≤1) →
      ‖∑ j∈range M, b j*∑ d∈range Q, a d*bandWave X Y Q M l e d j‖^2 ≤
        (M:ℝ)*Q*(2*q*M+Q*(10*M*(M:ℝ)^(-κ/(2^r:ℕ)))) := by
  filter_upwards [polynomial_window r δ κ hκ hsmall hgap,eventually_ge_atTop 1] with M poly hM
  intro Q q X Y l e a b hQ hq hX hlow hup hpert ha hb
  let B := 10*M*(M:ℝ)^(-κ/(2^r:ℕ))
  let z := bandWave X Y Q M l e
  let corr := fun d k => ‖∑ j∈range M, z d j*conj (z k j)‖
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hB : 0≤B := by dsimp [B]; positivity
  have hz (d j : ℕ) : ‖z d j‖≤1 := by
    unfold z bandWave
    split <;> simp [monoPhase,wave_norm]
  have hnear (d k : ℕ) : corr d k≤M := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j∈range M,(1:ℝ) := by
        apply sum_le_sum; intro j hj
        rw [norm_mul,RCLike.norm_conj]
        simpa using mul_le_mul (hz d j) (hz k j) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  have hfar (d k : ℕ) (hd : d<Q) (hk : k<Q) (hg : d+q≤k) : corr d k≤B := by
    let u := (Q:ℝ)+d
    let v := (Q:ℝ)+k
    have hQu : (Q:ℝ)≤u := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hu := hQ'.trans_le hQu
    have hv : 0<v := by dsimp [v]; positivity
    have hug : u+q≤v := by
      have hh : (d:ℝ)+q≤k := by exact_mod_cast hg
      dsimp [u,v]; linarith
    have hvQ : v≤2*Q := by
      have hh : (k:ℝ)≤Q := by exact_mod_cast hk.le
      dsimp [v]; linarith
    obtain ⟨h₁,h₂,h₃⟩ := window_pair_bounds X Y Q u v q hX hQ' hq' hQu hug hvQ
    have hnn : 0≤(kernelPair X Y u v).1 := (by positivity : 0 ≤ X*q/(4*(Q:ℝ)^2)).trans h₁
    have hpre (t : ℕ) (ht : t≤M) :
        ‖∑ j∈range t, monoPhase (kernelPair X Y u v).1 (kernelPair X Y u v).2 M j‖
          ≤ 5*M*(M:ℝ)^(-κ/(2^r:ℕ)) :=
      poly t _ _ ht (hlow.trans h₁) (h₂.trans hup) (h₃.trans (mul_le_mul_of_nonneg_left hpert hnn))
    have heq (j : ℕ) : z d j*conj (z k j) =
        if max (l d) (l k)≤j ∧ j< min (e d) (e k) then
          monoPhase (kernelPair X Y u v).1 (kernelPair X Y u v).2 M j else 0 := by
      dsimp [z,bandWave]
      by_cases h₁ : l d≤j ∧ j<e d <;> by_cases h₂ : l k≤j ∧ j<e k
      · simp only [if_pos h₁,if_pos h₂,if_pos (by omega : max (l d) (l k)≤j ∧ j< min (e d) (e k))]
        exact wave_product X Y u v hu hv M j hM
      all_goals simp [h₁,h₂,show ¬(max (l d) (l k)≤j ∧ j< min (e d) (e k)) by omega] <;> intros <;> omega
    unfold corr
    simp_rw [heq]
    apply (oscillating_subwindow _ _ _ _ _ hpre).trans
    dsimp [B]; ring_nf <;> exact le_rfl
  have hrow (d : ℕ) (hd : d∈range Q) :
      ∑ k∈range Q, ‖a d‖*‖a k‖*corr d k ≤ (2*q:ℝ)*M+Q*B := by
    calc
      _ ≤ ∑ k∈range Q, ((if d<k+q ∧ k<d+q then (M:ℝ) else 0)+B) := by
        apply sum_le_sum; intro k hk
        have hcoef : ‖a d‖*‖a k‖ ≤ 1 := by simpa using mul_le_mul (ha d hd) (ha k hk) (norm_nonneg _) zero_le_one
        apply (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans
        split_ifs with hp
        · linarith [hnear d k]
        · rw [zero_add]
          rcases (by omega : d+q≤k ∨ k+q≤d) with hh|hh
          · exact hfar d k (mem_range.mp hd) (mem_range.mp hk) hh
          · change ‖∑ j∈range M,z d j*conj (z k j)‖≤B
            rw [swap_correlation]
            exact hfar k d (mem_range.mp hk) (mem_range.mp hd) hh
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_filter]
        simp only [sum_const,nsmul_eq_mul,card_range]
        have hc : ((range Q).filter (fun k => d<k+q ∧ k<d+q)).card ≤ 2*q := by
          calc
            _ ≤ (Ico (d+1-q) (d+q)).card := by
              apply card_le_card; intro k hk
              have hh := (mem_filter.mp hk).2
              exact mem_Ico.mpr ⟨by omega,hh.2⟩
            _ ≤ _ := by rw [Nat.card_Ico]; omega
        gcongr; exact_mod_cast hc
  have hsum := sum_le_sum (s:=range Q) hrow
  simp only [sum_const,nsmul_eq_mul,card_range] at hsum
  have hbs : ∑ j ∈ range M, ‖b j‖^2 ≤ M := by
    calc
      _ ≤ ∑ _j ∈ range M, (1:ℝ) := sum_le_sum (fun j hj => pow_le_one₀ (norm_nonneg _) (hb _ hj))
      _ = _ := by simp
  apply (bilinear_correlation (range M) (range Q) a b z).trans
  rw [mul_assoc (M:ℝ)]
  exact mul_le_mul hbs hsum (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))) (Nat.cast_nonneg _)

#print axioms uniform_type_two
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology
noncomputable section

theorem partial_weight (f g : ℕ→ℂ) (N : ℕ) (B : ℝ) (hB : 0≤B)
    (h : ∀ t≤N, ‖∑ j∈range t,f j‖≤B) :
    ‖∑ j∈range N, g j*f j‖ ≤ B*(‖g N‖+∑ j∈range N,‖g (j+1)-g j‖) := by
  let s := fun t => ∑ i∈range t,f i
  have he (j : ℕ) : g j*f j=(g (j+1)*s (j+1)-g j*s j)-(g (j+1)-g j)*s (j+1) := by
    simp only [s,sum_range_succ]; ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_range_sub (fun j => g j*s j)]
  have hz : s 0=0 := by simp [s]
  rw [hz,mul_zero,sub_zero]
  apply (norm_sub_le ..).trans
  rw [norm_mul,mul_add,mul_sum]
  apply add_le_add
  · calc
      _ ≤ ‖g N‖*B := mul_le_mul_of_nonneg_left (h _ le_rfl) (norm_nonneg _)
      _ = _ := mul_comm ..
  · apply (norm_sum_le ..).trans
    apply sum_le_sum; intro j hj
    rw [norm_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (h _ (mem_range.mp hj)) (norm_nonneg _)

theorem uniform_type_one (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (Q : ℕ) (X Y : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ), 0<Q → 0<X →
      (M:ℝ)^(1+δ)≤X/(2*Q) → X/Q≤(M:ℝ)^((r:ℝ)+1) → |Y|/(X*Q)≤(M:ℝ)^(1-δ) →
      ‖∑ d∈range Q, a d*∑ j∈range M, b j*bandWave X Y Q M l e d j‖ ≤
        (∑ d∈range Q,‖a d‖)*(10*M*(M:ℝ)^(-κ/(2^r:ℕ)))*
          (‖b M‖+∑ j∈range M,‖b (j+1)-b j‖) := by
  filter_upwards [polynomial_window r δ κ hκ hsmall hgap,eventually_ge_atTop 1] with M poly hM
  intro Q X Y l e a b hQ hX hlow hup hpert
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
  let E := 5*M*(M:ℝ)^(-κ/(2^r:ℕ))
  let G := ‖b M‖+∑ j∈range M,‖b (j+1)-b j‖
  have hg (d : ℕ) (hd : d<Q) : ‖∑ j∈range M,b j*bandWave X Y Q M l e d j‖≤2*E*G := by
    let u := (Q:ℝ)+d
    have hQu : (Q:ℝ)≤u := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hu := hQ'.trans_le hQu
    have huQ : u≤2*Q := by
      have hh : (d:ℝ)≤Q := by exact_mod_cast hd.le
      dsimp [u]; linarith
    have hb' : |Y/u^2| ≤ X/u*(M:ℝ)^(1-δ) := by
      rw [abs_div,abs_of_pos (sq_pos_of_pos hu)]
      have hh := (div_le_iff₀ (mul_pos hX hQ')).mp hpert
      apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
      calc
        _ ≤ (M:ℝ)^(1-δ)*(X*Q) := hh
        _ ≤ (M:ℝ)^(1-δ)*(X*u) := by gcongr
        _ = _ := by field_simp <;> ring
    have hpre (t : ℕ) (ht : t≤M) : ‖∑ j∈range t,monoPhase (X/u) (Y/u^2) M j‖≤E :=
      poly t _ _ ht (hlow.trans (div_le_div_of_nonneg_left hX.le hu huQ))
        ((div_le_div_of_nonneg_left hX.le hQ' hQu).trans hup) hb'
    apply partial_weight _ _ _ _ (by dsimp [E]; positivity)
    intro t ht
    exact oscillating_subwindow _ t (l d) (e d) _ (fun s hs => hpre s (hs.trans ht))
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ d∈range Q,‖a d‖*(2*E*G) := by
      apply sum_le_sum; intro d hd
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg d (mem_range.mp hd)) (norm_nonneg _)
    _ = _ := by rw [←sum_mul]; dsimp [E,G]; ring

#print axioms uniform_type_one
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology
noncomputable section

set_option maxHeartbeats 900000 in
/-- A power saving for Type II rectangles, including a concrete choice of
the gap threshold. Scales are measured relative to the longer side M. -/
theorem type_two_power (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (Q : ℕ) (X Y : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ),
      (M:ℝ)^δ≤Q → (M:ℝ)^(1+2*δ)≤X/Q → X/Q≤(M:ℝ)^((r:ℝ)+1) →
      2*|Y|/(X*Q)≤(M:ℝ)^(1-δ) →
      (∀ d∈range Q, ‖a d‖≤1) → (∀ j∈range M, ‖b j‖≤1) →
      ‖∑ j∈range M, b j*∑ d∈range Q, a d*bandWave X Y Q M l e d j‖ ≤
        4*M*Q*(M:ℝ)^(-κ/(2*(2^r:ℕ))) := by
  let c := κ/(2^r:ℕ)
  have hc : 0<c := by dsimp [c]; positivity
  have hδ : 0<δ := lt_trans (by positivity) hgap
  have hcκ : c≤κ := by
    dsimp [c]; apply (div_le_iff₀ (by positivity)).mpr
    apply le_mul_of_one_le_right hκ.le
    exact_mod_cast (Nat.one_le_two_pow : 1≤2^r)
  have hδc : 0<δ-c := by
    nlinarith [mul_nonneg hκ.le (Nat.cast_nonneg r : (0:ℝ)≤r)]
  have hg := (tendsto_rpow_atTop hδc).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M:ℕ => (M:ℝ)) atTop atTop)
  filter_upwards [uniform_type_two r δ κ hκ hsmall hgap,hg.eventually (eventually_ge_atTop (8:ℝ)),
    eventually_ge_atTop 1] with M H h8 hM
  intro Q X Y l e a b hQ hlow hup hpert ha hb
  let x := (M:ℝ)
  have hx : 0<x := by dsimp [x]; positivity
  have hQ' : (0:ℝ)<Q := (Real.rpow_pos_of_pos hx δ).trans_le hQ
  have hXdiv := (Real.rpow_pos_of_pos hx (1+2*δ)).trans_le hlow
  have hX : 0<X := (div_pos_iff.mp hXdiv).elim And.left (fun hh => False.elim ((not_lt_of_ge hQ'.le) hh.2))
  let v := x^(-c)
  have hv : 0<v := Real.rpow_pos_of_pos hx _
  let q := ⌊(Q:ℝ)*v⌋₊
  have hmul : x^δ*v=x^(δ-c) := by rw [sub_eq_add_neg,Real.rpow_add hx]
  change 8≤x^(δ-c) at h8
  have hQv : 8≤(Q:ℝ)*v := by rw [←hmul] at h8; exact h8.trans (mul_le_mul_of_nonneg_right hQ hv.le)
  have hqlo : (Q:ℝ)*v/2≤(q:ℝ) := by
    have hh := Nat.lt_floor_add_one ((Q:ℝ)*v)
    change (Q:ℝ)*v < (q:ℝ)+1 at hh
    linarith
  have hqup : (q:ℝ)≤(Q:ℝ)*v := Nat.floor_le (by positivity)
  have hq : 0<q := by exact_mod_cast (by linarith : (0:ℝ)<q)
  have hscale : x^(1+2*δ)*v=x^(1+δ)*x^(δ-c) := by
    unfold v; rw [←Real.rpow_add hx,←Real.rpow_add hx]; congr 1; ring
  have hcoef : x^(1+δ)≤X*q/(4*(Q:ℝ)^2) := by
    have hh := mul_le_mul_of_nonneg_right hlow hv.le
    change x^(1+2*δ)*v≤X/Q*v at hh; rw [hscale] at hh
    have h8' := mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg hx.le (1+δ))
    have he : x^(1+δ)≤(X/Q)*v/8 := by linarith
    apply he.trans
    calc
      _ = X*((Q:ℝ)*v/2)/(4*(Q:ℝ)^2) := by field_simp <;> ring
      _ ≤ _ := by gcongr
  have HH := H Q q X Y l e a b (by exact_mod_cast hQ') hq hX hcoef hup hpert ha hb
  have hex : (x^(-κ/(2*(2^r:ℕ))))^2=v := by
    rw [←Real.rpow_mul_natCast hx.le]
    unfold v c; congr 1; push_cast; ring
  have he : (4*x*Q*x^(-κ/(2*(2^r:ℕ))))^2 = 16*x^2*Q^2*v := by
    rw [←hex]; ring
  have hh : (M:ℝ)*Q*(2*q*M+Q*(10*M*(M:ℝ)^(-κ/(2^r:ℕ))))≤
      (4*x*Q*x^(-κ/(2*(2^r:ℕ))))^2 := by
    rw [show -κ/(2^r:ℕ) = -c by dsimp [c]; ring]
    change x*Q*(2*q*x+Q*(10*x*v)) ≤ _
    rw [he]
    calc
      _ ≤ x*Q*(2*((Q:ℝ)*v)*x+Q*(10*x*v)) := by gcongr
      _ ≤ _ := by
        have hn := mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg (Q:ℝ))) hv.le
        nlinarith only [hn]
  exact le_of_sq_le_sq (HH.trans hh) (by positivity)

#print axioms type_two_power
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

def productWindow (L R : ℕ) := (((Icc 1 R) ×ˢ (Icc 1 R)).filter
  (fun p : ℕ×ℕ => L<p.1*p.2 ∧ p.1*p.2≤R))

theorem product_reindex {A : Type*} [AddCommMonoid A] (L R : ℕ) (f : ℕ→ℕ→A) :
    (∑ n∈Ioc L R, ∑ p∈n.divisorsAntidiagonal, f p.1 p.2) =
    ∑ p∈productWindow L R, f p.1 p.2 := by
  classical
  rw [sum_sigma' (Ioc L R) Nat.divisorsAntidiagonal (fun _ (p:ℕ×ℕ) => f p.1 p.2)]
  apply sum_bij (fun p _ => p.2)
  · intro ⟨n,p⟩ hp
    obtain ⟨hn,hm⟩ := mem_sigma.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    obtain ⟨he,hnz⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    obtain ⟨hu,hv⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hm
    have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hm))
    have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hm))
    simp only [productWindow,mem_filter,mem_product,mem_Icc,he]
    exact ⟨⟨⟨Nat.pos_of_ne_zero hu,h₁.trans hr⟩,⟨Nat.pos_of_ne_zero hv,h₂.trans hr⟩⟩,hl,hr⟩
  · intro ⟨n,p⟩ hp ⟨m,q⟩ hq he
    dsimp only at he
    subst q
    have h₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1
    have h₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hq).2).1
    simp only at h₁ h₂
    obtain rfl : n=m := h₁.symm.trans h₂
    rfl
  · intro p hp
    have hh := (mem_filter.mp hp).2
    refine ⟨⟨p.1*p.2,p⟩,mem_sigma.mpr ⟨mem_Ioc.mpr hh, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Nat.ne_of_gt ((Nat.zero_le L).trans_lt hh.1)⟩⟩,rfl⟩
  · intros; rfl

theorem convolution_window (A B : ArithmeticFunction ℝ) (L R : ℕ) (w : ℕ→ℂ) :
    (∑ n∈Ioc L R, ((A*B) n:ℂ)*w n) =
      ∑ p∈productWindow L R, (A p.1:ℂ)*(B p.2:ℂ)*w (p.1*p.2) := by
  rw [←product_reindex L R (fun d m => (A d:ℂ)*(B m:ℂ)*w (d*m))]
  apply sum_congr rfl; intro n hn
  rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl; intro p hp
  rw [Complex.ofReal_mul,(Nat.mem_divisorsAntidiagonal.mp hp).1]

/-- Exact hyperbolic product boundaries in a shifted dyadic rectangle. -/
theorem product_slice (L R Q M d j : ℕ) (hQ : 0<Q) :
    L<(Q+d)*(M+j) ∧ (Q+d)*(M+j)≤R ↔
      L/(Q+d)+1-M≤j ∧ j<R/(Q+d)+1-M := by
  have hu : 0<Q+d := by omega
  rw [Nat.mul_comm (Q+d),←Nat.div_lt_iff_lt_mul hu,←Nat.le_div_iff_mul_le hu]
  omega

#print axioms convolution_window
#print axioms product_slice
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset
noncomputable section

def dyadic (u : ℕ) := Nat.log 2 u
def blockIndex (p : ℕ×ℕ) := (dyadic p.1,dyadic p.2)

theorem dyadic_mem {x i : ℕ} (hx : 0<x) :
    dyadic x=i ↔ 2^i≤x ∧ x<2^(i+1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self _ hx.ne',Nat.lt_pow_succ_log_self (by decide) x⟩
  · rintro ⟨h₁,h₂⟩
    apply Nat.le_antisymm
    · by_contra! he
      have hh := (Nat.pow_le_pow_right (by decide : 0<2) he).trans (Nat.pow_log_le_self 2 hx.ne')
      omega
    · exact (Nat.le_log_iff_pow_le (by decide) hx.ne').mpr h₁

theorem dyadic_partition {A : Type*} [AddCommMonoid A] (L R : ℕ) (f : ℕ×ℕ→A) :
    ∑ p∈productWindow L R, f p =
      ∑ ij∈(range (dyadic R+1)) ×ˢ (range (dyadic R+1)),
        ∑ p∈(productWindow L R).filter (fun p => blockIndex p=ij), f p := by
  classical
  symm
  apply sum_fiberwise_of_maps_to
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  dsimp [blockIndex]
  simp only [mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨Nat.log_mono_right (mem_Icc.mp h₁).2,Nat.log_mono_right (mem_Icc.mp h₂).2⟩

#print axioms dyadic_partition
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset
noncomputable section

theorem dyadic_fiber {A : Type*} [AddCommMonoid A] (L R i k : ℕ) (f : ℕ×ℕ→A) :
    ∑ p∈(productWindow L R).filter (fun p => blockIndex p=(i,k)), f p =
      ∑ d∈range (2^i), ∑ j∈range (2^k),
        if L/(2^i+d)+1-2^k≤j ∧ j<R/(2^i+d)+1-2^k then f (2^i+d,2^k+j) else 0 := by
  classical
  let Q := 2^i
  let M := 2^k
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  let S := (productWindow L R).filter (fun p => blockIndex p=(i,k))
  let T := ((range Q) ×ˢ (range M)).filter
    (fun p : ℕ×ℕ => L<(Q+p.1)*(M+p.2) ∧ (Q+p.1)*(M+p.2)≤R)
  have hmem (u v : ℕ) : (u,v)∈S ↔
      (Q≤u ∧ u<2*Q) ∧ (M≤v ∧ v<2*M) ∧ L<u*v ∧ u*v≤R := by
    constructor
    · intro hp
      obtain ⟨hp,hkey⟩ := mem_filter.mp hp
      obtain ⟨hp,hwin⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      change (dyadic u,dyadic v)=(i,k) at hkey
      have h₁ := (dyadic_mem (show 0<u from (mem_Icc.mp hu).1)).mp (Prod.mk.inj hkey).1
      have h₂ := (dyadic_mem (show 0<v from (mem_Icc.mp hv).1)).mp (Prod.mk.inj hkey).2
      simpa only [Q,M,pow_succ'] using And.intro h₁ (And.intro h₂ hwin)
    · rintro ⟨h₁,h₂,hwin⟩
      have hu : 0<u := hQ.trans_le h₁.1
      have hv : 0<v := hM.trans_le h₂.1
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu,(Nat.le_mul_of_pos_right u hv).trans hwin.2⟩,
          mem_Icc.mpr ⟨hv,(Nat.le_mul_of_pos_left v hu).trans hwin.2⟩⟩,hwin⟩
      · apply Prod.ext
        · apply (dyadic_mem hu).mpr; simpa only [pow_succ'] using h₁
        · apply (dyadic_mem hv).mpr; simpa only [pow_succ'] using h₂
  calc
    _ = ∑ p∈T, f (Q+p.1,M+p.2) := by
      apply sum_bij' (fun p _ => (p.1-Q,p.2-M)) (fun p _ => (Q+p.1,M+p.2))
      · intro ⟨u,v⟩ hp
        obtain ⟨hu,hv,hh⟩ := (hmem u v).mp hp
        simp only [T,mem_filter,mem_product,mem_range]
        rw [Nat.add_sub_of_le hu.1,Nat.add_sub_of_le hv.1]
        exact ⟨⟨by omega,by omega⟩,hh⟩
      · intro ⟨d,j⟩ hp
        obtain ⟨h₁,hwin⟩ := mem_filter.mp hp
        obtain ⟨hd,hj⟩ := mem_product.mp h₁
        simp only [mem_range] at hd hj
        exact (hmem _ _).mpr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,hwin⟩
      · intro ⟨u,v⟩ hp
        obtain ⟨hu,hv,_⟩ := (hmem u v).mp hp
        simp only [Nat.add_sub_of_le hu.1,Nat.add_sub_of_le hv.1]
      · intro ⟨d,j⟩ hp; simp
      · intro ⟨u,v⟩ hp
        obtain ⟨hu,hv,_⟩ := (hmem u v).mp hp
        simp only [Nat.add_sub_of_le hu.1,Nat.add_sub_of_le hv.1]
    _ = _ := by
      unfold T
      rw [sum_filter,sum_product]
      apply sum_congr rfl; intro d hd
      apply sum_congr rfl; intro j hj
      simp only [product_slice L R Q M d j hQ]
      rfl

#print axioms dyadic_fiber
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction AsalSecim.ReciprocalKernel AsalSecim.PhaseSum
open scoped ArithmeticFunction
noncomputable section

def firstRow (L Q M d : ℕ) := L/(Q+d)+1-M
def invCoeff (A : ArithmeticFunction ℝ) (Q d : ℕ) : ℂ := (A (Q+d):ℂ)/((Q+d:ℕ):ℂ)

def phaseAt (X Y : ℝ) (n : ℕ) := wave (-(X/n+Y/(n:ℝ)^2))

theorem phase_factored (X Y : ℝ) (Q M d j : ℕ) :
    phaseAt X Y ((Q+d)*(M+j)) =
    monoPhase (X/((Q:ℝ)+d)) (Y/((Q:ℝ)+d)^2) M j := by
  unfold phaseAt monoPhase
  push_cast
  rw [mul_pow]
  simp only [div_div]

/-- A Dirichlet-convolution sum weighted by 1/n and a reciprocal polynomial
is exactly the sum of the two-variable windows to which the estimates apply. -/
theorem reciprocal_decomposition (A B : ArithmeticFunction ℝ) (L R : ℕ) (X Y : ℝ) :
    (∑ n∈Ioc L R, ((A*B) n:ℂ)*((n:ℂ)⁻¹*phaseAt X Y n)) =
    ∑ ij∈(range (dyadic R+1)) ×ˢ (range (dyadic R+1)),
      ∑ d∈range (2^ij.1), invCoeff A (2^ij.1) d*∑ j∈range (2^ij.2),
        invCoeff B (2^ij.2) j*
        bandWave X Y (2^ij.1) (2^ij.2) (firstRow L (2^ij.1) (2^ij.2))
          (firstRow R (2^ij.1) (2^ij.2)) d j := by
  rw [convolution_window,dyadic_partition]
  apply sum_congr rfl; intro ij _
  rw [dyadic_fiber]
  apply sum_congr rfl; intro d _
  rw [mul_sum]
  apply sum_congr rfl; intro j _
  unfold bandWave firstRow
  split_ifs
  · rw [phase_factored]
    unfold invCoeff
    push_cast
    rw [mul_inv_rev]
    ring
  · simp

#print axioms reciprocal_decomposition
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction AsalSecim.ReciprocalKernel
open scoped ArithmeticFunction
noncomputable section

def freqBlock (A B : ArithmeticFunction ℝ) (L R Q M : ℕ) (X Y : ℝ) :=
  ∑ d∈range Q, invCoeff A Q d*∑ j∈range M, invCoeff B M j*
    bandWave X Y Q M (firstRow L Q M) (firstRow R Q M) d j

def freqWindow (A : ArithmeticFunction ℝ) (L R : ℕ) (X Y : ℝ) :=
  ∑ n∈Ioc L R, (A n:ℂ)*((n:ℂ)⁻¹*phaseAt X Y n)

theorem vaughan_rectangles (L R U V : ℕ) (hV : V≤L) (X Y : ℝ) :
    freqWindow vonMangoldt L R X Y =
      ∑ ij∈(range (dyadic R+1)) ×ˢ (range (dyadic R+1)),
        (freqBlock (smallMu U) ArithmeticFunction.log L R (2^ij.1) (2^ij.2) X Y -
        freqBlock (smallCoeff U V) (zeta : ArithmeticFunction ℝ) L R (2^ij.1) (2^ij.2) X Y +
        freqBlock (largeMu U) (largeCoeff V) L R (2^ij.1) (2^ij.2) X Y) := by
  unfold freqWindow freqBlock
  rw [sum_add_distrib,sum_sub_distrib,←reciprocal_decomposition,←reciprocal_decomposition,←reciprocal_decomposition]
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl; intro n hn
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (vaughan U V)
  have hz : smallLambda V n=0 := by
    change (if n≤V then _ else _)=_
    rw [if_neg (by have := (mem_Ioc.mp hn).1; omega)]
  change vonMangoldt n=smallLambda V n+_ -_+_ at h
  rw [hz,zero_add] at h
  rw [h,Complex.ofReal_add,Complex.ofReal_sub]
  ring

#print axioms vaughan_rectangles
end
end AsalSecim.PrimeSums

namespace AsalSecim.ReciprocalKernel
open Filter Finset
open scoped Topology
noncomputable section

theorem type_two_normalized (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (Q : ℕ) (X Y : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ) (A B : ℝ),
      (M:ℝ)^δ≤Q → (M:ℝ)^(1+2*δ)≤X/Q → X/Q≤(M:ℝ)^((r:ℝ)+1) →
      2*|Y|/(X*Q)≤(M:ℝ)^(1-δ) → 0<A → 0<B →
      (∀ d∈range Q, ‖a d‖≤A/Q) → (∀ j∈range M, ‖b j‖≤B/M) →
      ‖∑ d∈range Q, a d*∑ j∈range M, b j*bandWave X Y Q M l e d j‖ ≤
        4*A*B*(M:ℝ)^(-κ/(2*(2^r:ℕ))) := by
  filter_upwards [type_two_power r δ κ hκ hsmall hgap,eventually_ge_atTop 1] with M H hM
  intro Q X Y l e a b A B hQ hl hu hp hA hB ha hb
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hq : (0:ℝ)<Q := (Real.rpow_pos_of_pos hm δ).trans_le hQ
  let p := A/(Q:ℝ)
  let q := B/(M:ℝ)
  have h₁ : 0<p := div_pos hA hq
  have h₂ : 0<q := div_pos hB hm
  let an := fun d => a d/(p:ℂ)
  let bn := fun j => b j/(q:ℂ)
  have hn := H Q X Y l e an bn hQ hl hu hp
    (by intro d hd; dsimp [an]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₁]
        exact (div_le_one h₁).mpr (ha d hd))
    (by intro j hj; dsimp [bn]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₂]
        exact (div_le_one h₂).mpr (hb j hj))
  have he : (∑ d∈range Q, a d*∑ j∈range M, b j*bandWave X Y Q M l e d j) =
      ((p:ℂ)*(q:ℂ))*(∑ j∈range M, bn j*∑ d∈range Q, an d*bandWave X Y Q M l e d j) := by
    simp_rw [mul_sum]
    rw [sum_comm (s:=range Q)]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro d _
    dsimp [an,bn]
    have hp' : (p:ℂ)≠0 := by exact_mod_cast h₁.ne'
    have hq' : (q:ℂ)≠0 := by exact_mod_cast h₂.ne'
    field_simp <;> ring
  rw [he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos h₁,abs_of_pos h₂]
  apply (mul_le_mul_of_nonneg_left hn (mul_nonneg h₁.le h₂.le)).trans_eq
  dsimp [p,q]; field_simp <;> ring

#print axioms type_two_normalized
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset ArithmeticFunction AsalSecim.PrimeSums
open scoped Topology
noncomputable section

theorem antitone_variation (f : ℕ→ℝ) (M : ℕ) (hp : 0≤f M)
    (hf : ∀ j<M, f (j+1)≤f j) :
    ‖(f M:ℂ)‖+∑ j∈range M,‖(f (j+1):ℂ)-(f j:ℂ)‖=f 0 := by
  have he (j : ℕ) (hj : j∈range M) : ‖(f (j+1):ℂ)-(f j:ℂ)‖=f j-f (j+1) := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hf j (mem_range.mp hj)))]
    ring
  rw [sum_congr rfl he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  have hh := sum_range_sub f M
  rw [show (∑ j∈range M, (f j-f (j+1))) = -(∑ j∈range M,(f (j+1)-f j)) by
    rw [←sum_neg_distrib]; simp,hh]
  ring

theorem uniform_type_one_antitone (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (Q : ℕ) (X Y : ℝ) (l e : ℕ→ℕ) (a : ℕ→ℂ) (f : ℕ→ℝ) (A : ℝ),
      0<Q → 0<X → (M:ℝ)^(1+δ)≤X/(2*Q) → X/Q≤(M:ℝ)^((r:ℝ)+1) →
      |Y|/(X*Q)≤(M:ℝ)^(1-δ) →
      (∀ d∈range Q,‖a d‖≤A/Q) → 0≤f M → (∀ j<M, f (j+1)≤f j) →
      ‖∑ d∈range Q, a d*∑ j∈range M, (f j:ℂ)*bandWave X Y Q M l e d j‖ ≤
        A*(10*M*(M:ℝ)^(-κ/(2^r:ℕ)))*f 0 := by
  filter_upwards [uniform_type_one r δ κ hκ hsmall hgap] with M H
  intro Q X Y l e a f A hQ hX hl hu hp ha hpos hf
  have hh := H Q X Y l e a (fun j => (f j:ℂ)) hQ hX hl hu hp
  rw [antitone_variation _ _ hpos hf] at hh
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hsum := sum_le_sum (s:=range Q) ha
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  rw [show (Q:ℝ)*(A/Q)=A by field_simp] at hsum
  have hf₀ : 0 ≤ f 0 := by
    have h := antitone_variation f M hpos hf
    rw [←h]; positivity
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by positivity)) hf₀)

theorem log_weight_decreases (M : ℕ) (h : Real.exp 1 ≤ (M:ℝ)) (j : ℕ) :
    Real.log ((M:ℝ)+(j+1:ℕ))/((M:ℝ)+(j+1:ℕ)) ≤ Real.log ((M:ℝ)+j)/((M:ℝ)+j) := by
  apply Real.log_div_self_antitoneOn
  · change Real.exp 1≤(M:ℝ)+j; linarith [(Nat.cast_nonneg j : (0:ℝ)≤j)]
  · change Real.exp 1≤(M:ℝ)+(j+1:ℕ); exact h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · push_cast; linarith

#print axioms uniform_type_one_antitone
#print axioms log_weight_decreases
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.PrimeSums
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction Topology
noncomputable section

theorem frequency_budget (L R U V : ℕ) (hV : V≤L) (X Y E : ℝ)
    (h₁ : ∀ i≤dyadic R, ∀ j≤dyadic R,
      ‖freqBlock (smallMu U) ArithmeticFunction.log L R (2^i) (2^j) X Y‖≤E)
    (h₂ : ∀ i≤dyadic R, ∀ j≤dyadic R,
      ‖freqBlock (smallCoeff U V) (zeta:ArithmeticFunction ℝ) L R (2^i) (2^j) X Y‖≤E)
    (h₃ : ∀ i≤dyadic R, ∀ j≤dyadic R,
      ‖freqBlock (largeMu U) (largeCoeff V) L R (2^i) (2^j) X Y‖≤E) :
    ‖freqWindow vonMangoldt L R X Y‖ ≤ 3*((dyadic R:ℝ)+1)^2*E := by
  rw [vaughan_rectangles L R U V hV]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ij∈(range (dyadic R+1)) ×ˢ (range (dyadic R+1)), (3*E) := by
      apply sum_le_sum
      intro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      simp only [mem_range,Nat.lt_succ_iff] at hi hj
      apply (norm_add_le ..).trans
      apply (add_le_add (norm_sub_le ..) le_rfl).trans <;>
        first | linarith only [h₁ i hi j hj,h₂ i hi j hj,h₃ i hi j hj] | skip
    _ = _ := by simp; ring

theorem dyadic_log_bound (R n : ℕ) (hRn : R≤n) (hn : 1≤n) :
    (dyadic R:ℝ)+1 ≤ (1+(Real.log 2)⁻¹)*(1+Real.log n) := by
  have hln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hh : (dyadic R:ℝ) ≤ (dyadic n:ℝ) := by exact_mod_cast Nat.log_mono_right hRn
  have hN := Real.natLog_le_logb n 2
  change (dyadic n:ℝ) ≤ Real.log n/Real.log 2 at hN
  rw [div_eq_mul_inv] at hN
  nlinarith [inv_nonneg.mpr hlog2.le]

#print axioms frequency_budget
#print axioms dyadic_log_bound
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset Filter ArithmeticFunction AsalSecim.ReciprocalKernel
open scoped ArithmeticFunction Topology
noncomputable section

theorem invCoeff_bound (A : ArithmeticFunction ℝ) (Q j : ℕ) (hQ : 0<Q) (C : ℝ)
    (h : |A (Q+j)| ≤ C) : ‖invCoeff A Q j‖≤ C/Q := by
  rw [invCoeff,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  exact div_le_div₀ ((abs_nonneg _).trans h) h (by exact_mod_cast hQ)
    (by exact_mod_cast Nat.le_add_right Q j)

theorem vaughan_type_two_block (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (Q L R U V : ℕ) (X Y : ℝ), (M:ℝ)^δ≤Q →
      (M:ℝ)^(1+2*δ)≤X/Q → X/Q≤(M:ℝ)^((r:ℝ)+1) →
      2*|Y|/(X*Q)≤(M:ℝ)^(1-δ) →
      ‖freqBlock (largeMu U) (largeCoeff V) L R Q M X Y‖ ≤
        4*(1+Real.log (2*(M:ℝ)))*(M:ℝ)^(-κ/(2*(2^r:ℕ))) := by
  filter_upwards [type_two_normalized r δ κ hκ hsmall hgap,eventually_ge_atTop 1] with M H hM
  intro Q L R U V X Y hQ hl hu hp
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hm1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hq : 0<Q := by exact_mod_cast ((Real.rpow_pos_of_pos hm δ).trans_le hQ)
  have hlog : 0≤Real.log (2*(M:ℝ)) := Real.log_nonneg (by linarith)
  have hh := H Q X Y (firstRow L Q M) (firstRow R Q M)
    (invCoeff (largeMu U) Q) (invCoeff (largeCoeff V) M)
    1 (1+Real.log (2*(M:ℝ))) hQ hl hu hp zero_lt_one (by linarith)
    (fun d _ => invCoeff_bound _ Q d hq 1 (largeMu_control _ _).1)
    (by
      intro j hj
      apply invCoeff_bound _ M j hM
      obtain ⟨hpos,hup,_⟩ := largeCoeff_control V (M+j)
      rw [abs_of_nonneg hpos]
      have hlt : (j:ℝ)≤M := by exact_mod_cast (mem_range.mp hj).le
      have hmono := Real.log_le_log (by positivity : (0:ℝ)<(M+j:ℕ))
        (show ((M+j:ℕ):ℝ) ≤ 2*(M:ℝ) by push_cast; linarith)
      linarith)
  simpa only [mul_one,freqBlock] using hh

#print axioms vaughan_type_two_block
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset Filter ArithmeticFunction AsalSecim.ReciprocalKernel
open scoped ArithmeticFunction Topology
noncomputable section

theorem vaughan_type_one_blocks (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (Q L R U V : ℕ) (X Y : ℝ), 0<Q → 0<X →
      (M:ℝ)^(1+δ)≤X/(2*Q) → X/Q≤(M:ℝ)^((r:ℝ)+1) → |Y|/(X*Q)≤(M:ℝ)^(1-δ) →
      ‖freqBlock (smallMu U) ArithmeticFunction.log L R Q M X Y‖ ≤
        10*Real.log M*(M:ℝ)^(-κ/(2^r:ℕ)) ∧
      ‖freqBlock (smallCoeff U V) (zeta:ArithmeticFunction ℝ) L R Q M X Y‖ ≤
        10*Real.log (2*(Q:ℝ))*(M:ℝ)^(-κ/(2^r:ℕ)) := by
  filter_upwards [uniform_type_one_antitone r δ κ hκ hsmall hgap,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
    with M H hM hexp
  intro Q L R U V X Y hQ hX hl hu hp
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hm1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hlog (j : ℕ) : invCoeff ArithmeticFunction.log M j =
      ((Real.log ((M:ℝ)+j)/((M:ℝ)+j):ℝ):ℂ) := by
    simp [invCoeff,ArithmeticFunction.log_apply]
  have hone (j : ℕ) : invCoeff (zeta:ArithmeticFunction ℝ) M j = ((((M:ℝ)+j)⁻¹:ℝ):ℂ) := by
    simp [invCoeff,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne (by omega : M+j≠0)]
  constructor
  · have hh := H Q X Y (firstRow L Q M) (firstRow R Q M) (invCoeff (smallMu U) Q)
      (fun j => Real.log ((M:ℝ)+j)/((M:ℝ)+j)) 1 hQ hX hl hu hp
      (fun d _ => invCoeff_bound _ Q d hQ 1 (truncated_abs U (Q+d)))
      (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)) (fun j _ => log_weight_decreases M hexp j)
    unfold freqBlock
    simp_rw [hlog]
    apply hh.trans_eq
    simp; field_simp <;> ring
  · have hh := H Q X Y (firstRow L Q M) (firstRow R Q M) (invCoeff (smallCoeff U V) Q)
      (fun j => ((M:ℝ)+j)⁻¹) (Real.log (2*(Q:ℝ))) hQ hX hl hu hp
      (by intro d hd
          apply invCoeff_bound _ Q d hQ
          apply (smallCoeff_bound U V (Q+d)).trans
          have hd' : (d:ℝ)≤Q := by exact_mod_cast (mem_range.mp hd).le
          apply Real.log_le_log (by positivity)
          push_cast; linarith) (by positivity)
      (by intro j _
          apply inv_anti₀ (by positivity)
          push_cast; linarith)
    unfold freqBlock
    simp_rw [hone]
    apply hh.trans_eq
    simp; field_simp <;> ring

#print axioms vaughan_type_one_blocks
end
end AsalSecim.PrimeSums

namespace AsalSecim.ReciprocalKernel
open Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 1200000 in
/-- Translate a global size range into all frequency conditions on a dyadic
rectangle, uniformly in the integer sides and in both frequencies. -/
theorem rectangle_frequency_geometry :
    ∀ᶠ n : ℕ in atTop, ∀ (Q M : ℕ) (X Y : ℝ), 0<Q → 0<M → (M:ℝ)≤n →
      (n:ℝ)^(1/60:ℝ)≤M → (n:ℝ)^(-1/100:ℝ)*X≤(n:ℝ)^(1:ℝ) →
      (n:ℝ)/2≤X → |Y|≤X*(n:ℝ)^(1/100:ℝ) →
      (n:ℝ)^(1/4:ℝ)≤(Q:ℝ)*M → (Q:ℝ)*M≤(n:ℝ)^(91/100:ℝ) →
      (M:ℝ)^(1+2*(1/1000:ℝ))≤X/(2*Q) ∧
      X/Q≤(M:ℝ)^((64:ℝ)+1) ∧
      2*|Y|/(X*Q)≤(M:ℝ)^(1-(1/1000:ℝ)) := by
  have hpow (t : ℝ) (ht : 0<t) := (tendsto_rpow_atTop ht).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [(hpow (88/1000) (by norm_num)).eventually (eventually_ge_atTop (4:ℝ)),
    (hpow (239/1000) (by norm_num)).eventually (eventually_ge_atTop (2:ℝ)),eventually_ge_atTop 1]
    with n hn₁ hn₂ hn
  intro Q M X Y hQ hM hMn hMN hXup hXlo hY hP hP'
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hx : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one hn'
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hX : 0<X := lt_of_lt_of_le (by positivity) hXlo
  change (4:ℝ)≤(n:ℝ)^(88/1000:ℝ) at hn₁
  change (2:ℝ)≤(n:ℝ)^(239/1000:ℝ) at hn₂
  have hfirst : (Q:ℝ)*M*(M:ℝ)^(2*(1/1000:ℝ)) ≤ (n:ℝ)/4 := by
    have h₁ := Real.rpow_le_rpow hm.le hMn (by norm_num : (0:ℝ)≤2*(1/1000:ℝ))
    have h₂ := mul_le_mul hP' h₁ (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hx.le _)
    rw [←Real.rpow_add hx] at h₂
    have he : (n:ℝ)^(91/100+2*(1/1000):ℝ)*(n:ℝ)^(88/1000:ℝ)=(n:ℝ) := by
      rw [←Real.rpow_add hx]; norm_num
    have hh := mul_le_mul_of_nonneg_left hn₁ (Real.rpow_nonneg hx.le (91/100+2*(1/1000):ℝ))
    linarith only [h₂,hh,he]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [Real.rpow_add hm,Real.rpow_one]
    linarith only [hfirst,hXlo]
  have hupper : X≤(n:ℝ)^(1+1/100:ℝ) := by
    have hp := mul_le_mul_of_nonneg_left hXup (Real.rpow_nonneg hx.le (1/100:ℝ))
    rw [←mul_assoc,←Real.rpow_add hx,show (1/100:ℝ)+ -1/100=0 by norm_num,Real.rpow_zero,one_mul,
      ←Real.rpow_add hx] at hp
    convert hp using 1 <;> norm_num
  constructor
  · have hhigh : (n:ℝ)^(1+1/100:ℝ)≤(M:ℝ)^((64:ℝ)+1) := by
      apply (Real.rpow_le_rpow_of_exponent_le hn' (show (1+1/100:ℝ)≤(1/60)*65 by norm_num)).trans
      rw [Real.rpow_mul hx.le]
      rw [show (64:ℝ)+1=65 by norm_num]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hMN (by norm_num)
    apply (div_le_iff₀ hq).mpr
    exact (hupper.trans hhigh).trans (le_mul_of_one_le_right (Real.rpow_nonneg hm.le _) (by exact_mod_cast hQ))
  · have hmδ := Real.rpow_le_rpow hm.le hMn (by norm_num : (0:ℝ)≤1/1000)
    have he : (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(1/1000:ℝ)*(n:ℝ)^(239/1000:ℝ)=(n:ℝ)^(1/4:ℝ) := by
      rw [←Real.rpow_add hx,←Real.rpow_add hx]; norm_num
    have hh := mul_le_mul_of_nonneg_left hn₂ (mul_nonneg (Real.rpow_nonneg hx.le (1/100:ℝ))
      (Real.rpow_nonneg hx.le (1/1000:ℝ)))
    have haux : 2*(n:ℝ)^(1/100:ℝ)*(M:ℝ)^(1/1000:ℝ)≤(Q:ℝ)*M := by
      nlinarith only [hP,he,hh,mul_le_mul_of_nonneg_left hmδ (by positivity : 0≤2*(n:ℝ)^(1/100:ℝ))]
    apply (div_le_iff₀ (mul_pos hX hq)).mpr
    have hMδ := Real.rpow_pos_of_pos hm (1/1000:ℝ)
    apply (mul_le_mul_iff_left₀ hMδ).mp
    have heM : (M:ℝ)^(1-1/1000:ℝ)*(M:ℝ)^(1/1000:ℝ)=M := by
      rw [←Real.rpow_add hm]; norm_num
    nlinarith only [mul_le_mul_of_nonneg_left haux hX.le,
      mul_le_mul_of_nonneg_right hY hMδ.le,congrArg (fun y:ℝ => y*(X*Q)) heM]

#print axioms rectangle_frequency_geometry
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

def supported (A B : ArithmeticFunction ℝ) (L R Q M : ℕ) : Prop :=
  ∃ d<Q, ∃ j<M, L<(Q+d)*(M+j) ∧ (Q+d)*(M+j)≤R ∧ A (Q+d)≠0 ∧ B (M+j)≠0

theorem empty_block (A B : ArithmeticFunction ℝ) (L R Q M : ℕ) (X Y : ℝ) (hQ : 0<Q)
    (hs : ¬supported A B L R Q M) : freqBlock A B L R Q M X Y=0 := by
  unfold freqBlock
  apply sum_eq_zero; intro d hd
  rw [mul_sum]
  apply sum_eq_zero; intro j hj
  unfold AsalSecim.ReciprocalKernel.bandWave firstRow
  split_ifs with hwin
  · have hh := (product_slice L R Q M d j hQ).mpr hwin
    by_cases h : A (Q+d)=0
    · simp [invCoeff,h]
    · have hb : B (M+j)=0 := by
        by_contra hn
        exact hs ⟨d,mem_range.mp hd,j,mem_range.mp hj,hh.1,hh.2,h,hn⟩
      simp [invCoeff,hb]
  · simp

theorem supported_range {A B : ArithmeticFunction ℝ} {L R Q M : ℕ}
    (hs : supported A B L R Q M) : L<4*(Q*M) ∧ Q*M≤R := by
  obtain ⟨d,hd,j,hj,h₁,h₂,_⟩ := hs
  have hp : (Q+d)*(M+j)<(2*Q)*(2*M) := Nat.mul_lt_mul_of_lt_of_le (by omega)
    (by omega) (by omega)
  exact ⟨by nlinarith only [h₁,hp],
    (Nat.mul_le_mul (Nat.le_add_right Q d) (Nat.le_add_right M j)).trans h₂⟩

theorem supported_large {U V L R Q M : ℕ}
    (hs : supported (largeMu U) (largeCoeff V) L R Q M) : U<2*Q ∧ V<2*M := by
  obtain ⟨d,hd,j,hj,_,_,h₁,h₂⟩ := hs
  have hu := mt (largeMu_control U (Q+d)).2 h₁
  have hv := mt (largeCoeff_control V (M+j)).2.2 h₂
  omega

theorem supported_small_mu {U L R Q M : ℕ}
    (hs : supported (smallMu U) ArithmeticFunction.log L R Q M) : Q≤U := by
  obtain ⟨d,hd,j,hj,_,_,hh,_⟩ := hs
  by_contra! hu
  apply hh; change (if Q+d≤U then _ else _)=0
  rw [if_neg (by omega)]

theorem supported_small_coeff {U V L R Q M : ℕ}
    (hs : supported (smallCoeff U V) (zeta:ArithmeticFunction ℝ) L R Q M) : Q≤U*V := by
  obtain ⟨d,hd,j,hj,_,_,hh,_⟩ := hs
  by_contra! hu
  exact hh (smallCoeff_support U V (Q+d) (by omega))

#print axioms empty_block
#print axioms supported_large
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Filter Finset ArithmeticFunction AsalSecim.ReciprocalKernel
open scoped ArithmeticFunction Topology
noncomputable section

def smallCut (n : ℕ) := ⌊(n:ℝ)^(1/30:ℝ)⌋₊

theorem smallCut_geometry :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/60:ℝ)≤(smallCut n:ℝ)/2 ∧
      (smallCut n:ℝ)^2≤(n:ℝ)^(1/15:ℝ) ∧ 1≤ smallCut n := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/60)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [h.eventually (eventually_ge_atTop 3),eventually_ge_atTop 1] with n hn hN
  change 3≤(n:ℝ)^(1/60:ℝ) at hn
  have hh : ((n:ℝ)^(1/60:ℝ))^2=(n:ℝ)^(1/30:ℝ) := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  have hhi := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/30:ℝ))
  have hlo := Nat.lt_floor_add_one ((n:ℝ)^(1/30:ℝ))
  change (_:ℝ) < (smallCut n:ℝ)+1 at hlo
  change (smallCut n:ℝ) ≤ _ at hhi
  have hb : (n:ℝ)^(1/60:ℝ) ≤ (smallCut n:ℝ)/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0≤(n:ℝ)^(1/60:ℝ)),hh,hlo,hn]
  refine ⟨hb,?_,?_⟩
  · apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2).trans_eq
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  · exact_mod_cast (show (1:ℝ)≤ smallCut n by linarith)

theorem small_inner_side {n Q M : ℕ} (hn : 1≤n)
    (hP : (n:ℝ)^(1/4:ℝ)≤(Q:ℝ)*M) (hQ : (Q:ℝ)≤(n:ℝ)^(1/15:ℝ)) :
    (n:ℝ)^(1/60:ℝ)≤M := by
  have hx1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hx := zero_lt_one.trans_le hx1
  have hp := Real.rpow_pos_of_pos hx (1/15:ℝ)
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = (n:ℝ)^(1/15+1/60:ℝ) := (Real.rpow_add hx _ _).symm
    _ ≤ (n:ℝ)^(1/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    _ ≤ (Q:ℝ)*M := hP
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg M)

theorem product_window_geometry (L R : ℕ→ℕ)
    (hL : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ)≤L n)
    (hR : ∀ᶠ n : ℕ in atTop, (R n:ℝ)≤(n:ℝ)^(91/100:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q M:ℕ), L n<4*(Q*M) → Q*M≤R n →
      (n:ℝ)^(1/4:ℝ)≤(Q:ℝ)*M ∧ (Q:ℝ)*M≤(n:ℝ)^(91/100:ℝ) := by
  filter_upwards [hL,hR] with n hh hl
  intro Q M hq hm
  have h₁ : (L n:ℝ)<4*((Q:ℝ)*M) := by exact_mod_cast hq
  have h₂ : (Q:ℝ)*M≤R n := by exact_mod_cast hm
  exact ⟨by linarith, h₂.trans hl⟩

#print axioms smallCut_geometry
#print axioms small_inner_side
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction Topology
noncomputable section

theorem supported_geometry (L R : ℕ→ℕ) (hL : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ)≤L n)
    (hR : ∀ᶠ n : ℕ in atTop, (R n:ℝ)≤(n:ℝ)^(91/100:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q M:ℕ), 0<Q → 0<M →
    let u := smallCut n
    (supported (smallMu u) ArithmeticFunction.log (L n) (R n) Q M ∨
     supported (smallCoeff u u) (zeta:ArithmeticFunction ℝ) (L n) (R n) Q M ∨
     supported (largeMu u) (largeCoeff u) (L n) (R n) Q M) →
    (n:ℝ)^(1/4:ℝ)≤(Q:ℝ)*M ∧ (Q:ℝ)*M≤(n:ℝ)^(91/100:ℝ) ∧
    (n:ℝ)^(1/60:ℝ)≤M ∧ (M:ℝ)≤n ∧ (Q:ℝ)≤n ∧
    (supported (largeMu u) (largeCoeff u) (L n) (R n) Q M → (M:ℝ)^(1/1000:ℝ)≤Q) := by
  filter_upwards [smallCut_geometry,product_window_geometry L R hL hR,eventually_ge_atTop 1]
    with n hcut hg hn
  intro Q M hQ hM
  dsimp only
  intro hs
  have hp : L n<4*(Q*M) ∧ Q*M≤R n := by
    rcases hs with h|h|h <;> exact supported_range h
  obtain ⟨hP,hP'⟩ := hg Q M hp.1 hp.2
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hh : (n:ℝ)^(91/100:ℝ)≤n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show (91/100:ℝ)≤1 by norm_num)
  have hm : (M:ℝ)≤n := (le_mul_of_one_le_left (Nat.cast_nonneg M) (by exact_mod_cast hQ)).trans (hP'.trans hh)
  have hq : (Q:ℝ)≤n := (le_mul_of_one_le_right (Nat.cast_nonneg Q) (by exact_mod_cast hM)).trans (hP'.trans hh)
  have hu : (smallCut n:ℝ)≤(smallCut n:ℝ)^2 := by
    have hu' : (1:ℝ)≤ smallCut n := by exact_mod_cast hcut.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (Nat.cast_nonneg (smallCut n) : (0:ℝ)≤ smallCut n)]
  refine ⟨hP,hP',?_,hm,hq,?_⟩
  · rcases hs with h|h|h
    · apply small_inner_side hn hP
      have h₁ : (Q:ℝ)≤ smallCut n := by exact_mod_cast supported_small_mu h
      exact h₁.trans (hu.trans hcut.2.1)
    · apply small_inner_side hn hP
      have h₁ : (Q:ℝ)≤(smallCut n:ℝ)^2 := by
        simpa [pow_two] using (show (Q:ℝ) ≤ ((smallCut n:ℝ)*(smallCut n:ℝ)) by exact_mod_cast supported_small_coeff h)
      exact h₁.trans hcut.2.1
    · have h₁ : (smallCut n:ℝ)<2*(M:ℝ) := by exact_mod_cast (supported_large h).2
      linarith [hcut.1]
  · intro h
    have h₁ : (smallCut n:ℝ)<2*(Q:ℝ) := by exact_mod_cast (supported_large h).1
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by norm_num : (0:ℝ)≤1/1000)).trans
    apply (Real.rpow_le_rpow_of_exponent_le hn' (show (1/1000:ℝ)≤1/60 by norm_num)).trans
    linarith [hcut.1]

#print axioms supported_geometry
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset Filter ArithmeticFunction AsalSecim.ReciprocalKernel
open scoped ArithmeticFunction Topology
noncomputable section

set_option maxHeartbeats 900000 in
/-- One uniform power saving for the entire von Mangoldt-weighted, mixed
reciprocal frequency on any window within the indicated polynomial range. -/
theorem full_frequency_window (L R : ℕ→ℕ)
    (hL : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ)≤L n)
    (hR : ∀ᶠ n : ℕ in atTop, (R n:ℝ)≤(n:ℝ)^(91/100:ℝ)) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : ℝ,
      (n:ℝ)^(-1/100:ℝ)*X≤(n:ℝ)^(1:ℝ) → (n:ℝ)/2≤X → |Y|≤X*(n:ℝ)^(1/100:ℝ) →
      ‖freqWindow vonMangoldt (L n) (R n) X Y‖ ≤
      30*((dyadic (R n):ℝ)+1)^2*(1+Real.log (2*(n:ℝ)))*(n:ℝ)^(-η) := by
  let r : ℕ := 64
  let δ : ℝ := 1/1000
  let κ : ℝ := 1/1000000
  let c : ℝ := κ/(2*(2^r:ℕ))
  have hκ : 0<κ := by norm_num [κ]
  have hsmall : κ*(r+2)<1 := by norm_num [κ,r]
  have hgap : κ*(2*r+2)<δ := by norm_num [κ,r,δ]
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c/60,by positivity,?_⟩
  obtain ⟨K₁,hK₁⟩ := eventually_atTop.mp (vaughan_type_one_blocks r δ κ hκ hsmall hgap)
  obtain ⟨K₂,hK₂⟩ := eventually_atTop.mp (vaughan_type_two_block r δ κ hκ hsmall hgap)
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/60)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hs.eventually (eventually_ge_atTop (↑(max K₁ K₂):ℝ)),
    supported_geometry L R hL hR, rectangle_frequency_geometry, hL, eventually_ge_atTop 1]
    with n hK geom freq hL' hn
  intro X Y hXup hXlo hY
  let u := smallCut n
  let E := 10*(1+Real.log (2*(n:ℝ)))*(n:ℝ)^(-(c/60))
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hx := zero_lt_one.trans_le hn'
  have hX : 0<X := (by positivity : 0<(n:ℝ)/2).trans_le hXlo
  have hlog : 0≤Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hE : 0≤E := by dsimp [E]; positivity
  have hV : u≤L n := by
    apply Nat.le_of_lt_succ
    have h₁ := Nat.floor_le (Real.rpow_nonneg hx.le (1/30:ℝ))
    change (u:ℝ)≤_ at h₁
    have h₂ := Real.rpow_le_rpow_of_exponent_le hn' (show (1/30:ℝ)≤1/4 by norm_num)
    have hpos := Real.rpow_pos_of_pos hx (1/4:ℝ)
    exact_mod_cast (show (u:ℝ)<(L n:ℝ)+1 by linarith)
  have block (Q M : ℕ) (hQ : 0<Q) (hM : 0<M) :
      ‖freqBlock (smallMu u) ArithmeticFunction.log (L n) (R n) Q M X Y‖≤E ∧
      ‖freqBlock (smallCoeff u u) (zeta:ArithmeticFunction ℝ) (L n) (R n) Q M X Y‖≤E ∧
      ‖freqBlock (largeMu u) (largeCoeff u) (L n) (R n) Q M X Y‖≤E := by
    let s₁ := supported (smallMu u) ArithmeticFunction.log (L n) (R n) Q M
    let s₂ := supported (smallCoeff u u) (zeta:ArithmeticFunction ℝ) (L n) (R n) Q M
    let s₃ := supported (largeMu u) (largeCoeff u) (L n) (R n) Q M
    by_cases active : s₁ ∨ s₂ ∨ s₃
    · obtain ⟨hP,hP',hmin,hmn,hqn,hlarge⟩ := geom Q M hQ hM active
      obtain ⟨h1,h2,h3⟩ := freq Q M X Y hQ hM hmn hmin hXup hXlo hY hP hP'
      have hm1 : (1:ℝ)≤M := by exact_mod_cast hM
      have hq1 : (1:ℝ)≤Q := by exact_mod_cast hQ
      have hKM : max K₁ K₂≤M := by exact_mod_cast (le_trans hK hmin)
      have hpow₂ : (M:ℝ)^(-κ/(2*(2^r:ℕ)))≤(n:ℝ)^(-(c/60)) := by
        calc
          _ = (M:ℝ)^(-c) := by dsimp [c]; rw [neg_div]
          _ ≤ ((n:ℝ)^(1/60:ℝ))^(-c) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx _) hmin (by linarith)
          _ = _ := by rw [←Real.rpow_mul hx.le]; congr 1; ring
      have hpow₁ : (M:ℝ)^(-κ/(2^r:ℕ))≤(n:ℝ)^(-(c/60)) := by
        apply le_trans _ hpow₂
        apply Real.rpow_le_rpow_of_exponent_le hm1
        norm_num [r,κ]
      have hmLog := Real.log_le_log (zero_lt_one.trans_le hm1) (hmn.trans (by linarith : (n:ℝ)≤2*n))
      have hqLog := Real.log_le_log (by positivity : (0:ℝ)<2*Q)
        (mul_le_mul_of_nonneg_left hqn (by norm_num : (0:ℝ)≤2))
      have hprod := mul_pos hX (zero_lt_one.trans_le hq1)
      have hnom : |Y|/(X*Q) ≤ (M:ℝ)^(1-δ) := by
        apply le_trans _ h3
        exact div_le_div_of_nonneg_right (by linarith [abs_nonneg Y]) hprod.le
      have hi := hK₁ M ((le_max_left ..).trans hKM) Q (L n) (R n) u u X Y hQ hX
        ((Real.rpow_le_rpow_of_exponent_le hm1 (show 1+δ≤1+2*(1/1000:ℝ) by norm_num [δ])).trans h1) h2 hnom
      have bnd (K : ℝ) (hK : K≤Real.log (2*(n:ℝ))) :
          10*K*(M:ℝ)^(-κ/(2^r:ℕ))≤E := by
        unfold E
        apply mul_le_mul _ hpow₁ (Real.rpow_nonneg (Nat.cast_nonneg M) _) (by positivity)
        linarith
      refine ⟨hi.1.trans (bnd _ hmLog),hi.2.trans (bnd _ hqLog),?_⟩
      by_cases h₃ : s₃
      · have hlow := h1.trans (div_le_div_of_nonneg_left hX.le (by positivity : (0:ℝ)<Q)
            (by linarith : (Q:ℝ)≤2*Q))
        have H := hK₂ M ((le_max_right ..).trans hKM) Q (L n) (R n) u u X Y (hlarge h₃) hlow h2 h3
        apply H.trans
        unfold E
        apply mul_le_mul _ hpow₂ (Real.rpow_nonneg (Nat.cast_nonneg M) _) (by positivity)
        have hh := Real.log_le_log (by positivity : (0:ℝ)<2*M)
          (mul_le_mul_of_nonneg_left hmn (by norm_num : (0:ℝ)≤2))
        linarith
      · simpa [empty_block _ _ _ _ _ _ X Y hQ h₃] using hE
    · push_neg at active
      simpa only [empty_block _ _ _ _ _ _ X Y hQ active.1,empty_block _ _ _ _ _ _ X Y hQ active.2.1,
        empty_block _ _ _ _ _ _ X Y hQ active.2.2,norm_zero,and_self] using hE
  apply (frequency_budget _ _ u u hV X Y E (fun i _ j _ => (block _ _ (by positivity) (by positivity)).1)
    (fun i _ j _ => (block _ _ (by positivity) (by positivity)).2.1)
    (fun i _ j _ => (block _ _ (by positivity) (by positivity)).2.2)).trans_eq
  dsimp [E]; ring

#print axioms full_frequency_window
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Filter Finset ArithmeticFunction AsalSecim.PhaseSum
open scoped Topology ComplexConjugate
noncomputable section

theorem phase_neg (X Y : ℝ) (n : ℕ) : phaseAt (-X) (-Y) n = conj (phaseAt X Y n) := by
  unfold phaseAt
  rw [wave_conj]; congr 1; ring

theorem freq_neg (L R : ℕ) (X Y : ℝ) :
    freqWindow vonMangoldt L R (-X) (-Y) = conj (freqWindow vonMangoldt L R X Y) := by
  unfold freqWindow
  rw [map_sum]
  apply sum_congr rfl; intro n _
  rw [phase_neg,map_mul,map_mul,map_inv₀,Complex.conj_ofReal,map_natCast]

theorem integer_frequency_window (L R : ℕ→ℕ) (hL : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ)≤L n)
    (hR : ∀ᶠ n : ℕ in atTop, (R n:ℝ)≤(n:ℝ)^(91/100:ℝ)) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ k l : ℤ, k≠0 →
      |(k:ℝ)|≤(n:ℝ)^(1/100:ℝ) → |(l:ℝ)|≤(n:ℝ)^(1/100:ℝ) →
      ‖freqWindow vonMangoldt (L n) (R n) ((n:ℝ)/2*k) ((n:ℝ)/2*l)‖ ≤
      30*((dyadic (R n):ℝ)+1)^2*(1+Real.log (2*(n:ℝ)))*(n:ℝ)^(-η) := by
  obtain ⟨η,hη,H⟩ := full_frequency_window L R hL hR
  refine ⟨η,hη,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hh hn
  intro k l hk hk' hl
  have hx : (0:ℝ)<n := by exact_mod_cast hn
  have hscale : 0≤(n:ℝ)/2 := by positivity
  have hp (a b : ℤ) (ha : 0<a) (ha' : |(a:ℝ)|≤(n:ℝ)^(1/100:ℝ))
      (hb : |(b:ℝ)|≤(n:ℝ)^(1/100:ℝ)) :
      ‖freqWindow vonMangoldt (L n) (R n) ((n:ℝ)/2*a) ((n:ℝ)/2*b)‖ ≤
      30*((dyadic (R n):ℝ)+1)^2*(1+Real.log (2*(n:ℝ)))*(n:ℝ)^(-η) := by
    have ha1 : (1:ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
    apply hh
    · have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self (a:ℝ)).trans ha') hscale
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hx.le (-1/100:ℝ))
      have he : (n:ℝ)^(-1/100:ℝ)*(n:ℝ)^(1/100:ℝ)=1 := by rw [←Real.rpow_add hx]; norm_num
      rw [Real.rpow_one]
      nlinarith only [h₂,congrArg (fun t:ℝ => t*(n:ℝ)) he,hx]
    · exact le_mul_of_one_le_right hscale ha1
    · rw [abs_mul,abs_of_nonneg hscale]
      exact mul_le_mul (le_mul_of_one_le_right hscale ha1) hb (abs_nonneg _) (by positivity)
  rcases lt_or_gt_of_ne hk with h|h
  · have Hn := hp (-k) (-l) (by omega) (by simpa using hk') (by simpa using hl)
    push_cast at Hn
    rw [mul_neg,mul_neg,freq_neg,Complex.norm_conj] at Hn
    exact Hn
  · exact hp k l h hk' hl

#print axioms integer_frequency_window
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Filter Finset ArithmeticFunction
open scoped Topology
noncomputable section

theorem paper_frequency_geometry (t : ℝ) (ht : 1<t) :
    (∀ᶠ n:ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ)≤baseCut n t) ∧
    (∀ᶠ n:ℕ in atTop, (sliceEnd n:ℝ)≤(n:ℝ)^(91/100:ℝ)) := by
  constructor
  · have H := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
    filter_upwards [H.eventually (eventually_ge_atTop (5:ℝ)),eventually_ge_atTop 1] with n h5 hn
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hx := zero_lt_one.trans_le h1
    change 5≤(n:ℝ)^(1/12:ℝ) at h5
    have hp := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx.le (1/4:ℝ))
    have he : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(1/12:ℝ)=(n:ℝ)^(1/3:ℝ) := by rw [←Real.rpow_add hx]; norm_num
    rw [he] at hp
    have hh := Nat.lt_floor_add_one (t*AsalSecim.scale n)
    have htt := le_mul_of_one_le_left (Real.rpow_nonneg hx.le (1/3:ℝ)) ht.le
    change t*(n:ℝ)^(1/3:ℝ)<(baseCut n t:ℝ)+1 at hh
    linarith only [hp,hh,htt, Real.one_le_rpow h1 (by norm_num : (0:ℝ)≤1/4)]
  · filter_upwards [sander_cutoff_domains (1/40) (by norm_num) (by norm_num),eventually_ge_atTop 1] with n hh hn
    have h₁ := hh.2.2.1
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n)
      (show (9/10:ℝ)≤91/100 by norm_num)
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (9/10:ℝ)]

theorem paper_uniform_frequency (t : ℝ) (ht : 1<t) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop, ∀ k l : ℤ, k≠0 →
      |(k:ℝ)|≤(n:ℝ)^(1/100:ℝ) → |(l:ℝ)|≤(n:ℝ)^(1/100:ℝ) →
      ‖freqWindow vonMangoldt (baseCut n t) (sliceEnd n) ((n:ℝ)/2*k) ((n:ℝ)/2*l)‖ ≤
      30*((dyadic (sliceEnd n):ℝ)+1)^2*(1+Real.log (2*(n:ℝ)))*(n:ℝ)^(-η) :=
  integer_frequency_window _ _ (paper_frequency_geometry t ht).1 (paper_frequency_geometry t ht).2

#print axioms paper_uniform_frequency
end
end AsalSecim.PrimeSums
