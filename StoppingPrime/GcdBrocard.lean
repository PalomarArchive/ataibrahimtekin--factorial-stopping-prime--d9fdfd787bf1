module

public import StoppingPrime.GcdMinimum
public import StoppingPrime.GcdGrowth
public import StoppingPrime.BrocardPell

@[expose] public section

/-! Gₙ limitinden Brocard–Pell dosyasının analitik girdisi (`Brocard.AnalyticInput`). -/
namespace AsalSecim.GnBrocard
open Filter
open scoped Topology

theorem fact_eq (n : ℕ) : Brocard.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Brocard.fact, ih, Nat.factorial_succ, Nat.mul_comm]

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient; positivity

/-- Yeterince büyük n için n² < prefixG n (lastPrime n). -/
theorem big_G : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 < (prefixG n (lastPrime n) : ℝ) := by
  have hlim := Gn3.gcd_limit
  have h1 : ∀ᶠ n : ℕ in atTop,
      coefficient / 4 < Real.log (prefixG n (lastPrime n) : ℝ) / scale n :=
    hlim.eventually (lt_mem_nhds (by linarith [coefficient_pos]))
  have hlo : (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x ^ (1/3 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h2 : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n:ℝ)‖ ≤ (coefficient / 8) * ‖(n:ℝ) ^ (1/3 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      (hlo.bound (by linarith [coefficient_pos] : 0 < coefficient / 8))
  filter_upwards [h1, h2, eventually_gt_atTop 1] with n a b hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < scale n := by unfold scale; positivity
  have hG : (0:ℝ) < (prefixG n (lastPrime n) : ℝ) := by
    have : 0 < prefixG n (lastPrime n) := by
      unfold prefixG
      exact Finset.prod_pos (fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1.pos)
    exact_mod_cast this
  have hlogn : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg hlogn.le, Real.norm_of_nonneg (by positivity)] at b
  have a' : coefficient / 4 * scale n < Real.log (prefixG n (lastPrime n) : ℝ) := by
    rwa [lt_div_iff₀ hs] at a
  have b' : Real.log (n:ℝ) ≤ coefficient / 8 * scale n := b
  have : Real.log ((n:ℝ)^2) < Real.log (prefixG n (lastPrime n) : ℝ) := by
    rw [Real.log_pow]; push_cast; nlinarith [mul_pos coefficient_pos hs]
  exact (Real.log_lt_log_iff (by positivity) hG).mp this

/-- Yeterince büyük n için her uygun ayrışımda n² < ebob(a,u). -/
theorem large_gcd_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ a v, feasible n a v → n^2 < Nat.gcd a v := by
  filter_upwards [Gn.minimum_eventually, big_G] with n hm hb a v hf
  obtain ⟨p, u, hp, _, _, hmin⟩ := hm
  have hlp : lastPrime n = p := by unfold lastPrime; rw [hp]; rfl
  rw [hlp] at hb
  have : n^2 < prefixG n p := by exact_mod_cast hb
  exact lt_of_lt_of_le this (hmin a v hf)

theorem analytic_input : Brocard.AnalyticInput := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp large_gcd_eventually
  refine ⟨N, fun n hn A U hfac hcube => ?_⟩
  rw [fact_eq] at hfac hcube
  have hpos : 0 < A * (U * U) := by rw [← hfac]; exact n.factorial_pos
  have hA : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hU : 0 < U := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have := hN n hn A U ⟨hA, hU, by rw [hfac]; ring, hcube⟩
  simpa [pow_two] using this

/-- Koşulsuz sonuç: yeterince büyük n için n!+1 = m² çözümü, kendi Pell dizisinin
ilk iki teriminden biridir. -/
theorem eventual_first_two : Brocard.EventualFirstTwo :=
  Brocard.eventual_first_two analytic_input

#check @large_gcd_eventually
#check @analytic_input
#check @eventual_first_two
#print axioms large_gcd_eventually
#print axioms analytic_input
#print axioms eventual_first_two
end AsalSecim.GnBrocard
