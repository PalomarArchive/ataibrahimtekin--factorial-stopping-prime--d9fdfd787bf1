module

public import StoppingPrime.LowerEstimate

@[expose] public section

namespace AsalSecim.UpperPhase
open Filter Bands
open scoped Topology
set_option maxRecDepth 15000
noncomputable section

def headCut (b n : ℕ) : ℕ := ⌈Wt n^b⌉₊

theorem head_parameters (b : ℕ) (hb : b≠0) :
    Tendsto (headCut b) atTop atTop ∧
    (∀ᶠ n in atTop, (headCut b n:ℝ) ≤ (3^b+1)*(Real.log n)^b) ∧
    (∀ᶠ n in atTop, headCut b n ≤ paperK n) ∧
    (∀ᶠ n in atTop, Wt n^b ≤ (headCut b n:ℝ)) := by
  have hn : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n:ℕ => 2*(n:ℝ)) atTop atTop := hn.const_mul_atTop (by norm_num)
  have hw : Tendsto Wt atTop atTop := tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h2)
  have hp : Tendsto (fun n:ℕ => Wt n^b) atTop atTop := (tendsto_pow_atTop hb).comp hw
  have hlog := (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop (1:ℝ))
  have hcap : ∀ᶠ n:ℕ in atTop,(headCut b n:ℝ)≤ (3^b+1)*(Real.log n)^b := by
    filter_upwards [hlog,eventually_gt_atTop (0:ℕ)] with n hl hn'
    change 1≤Real.log (n:ℝ) at hl
    have hx : (0:ℝ)<n := by exact_mod_cast hn'
    have hwpos : 0≤Wt n := by unfold Wt; rw [Real.log_mul (by norm_num) hx.ne']; linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
    have hbw : Wt n≤3*Real.log n := by
      unfold Wt; rw [Real.log_mul (by norm_num) hx.ne']; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hz := pow_le_pow_left₀ hwpos hbw b
    rw [mul_pow] at hz
    have hh := Nat.ceil_lt_add_one (pow_nonneg hwpos b)
    change (⌈Wt n^b⌉₊:ℝ)≤_
    rw [add_mul,one_mul]
    exact hh.le.trans (add_le_add hz (one_le_pow₀ hl))
  have hsm := ((isLittleO_log_rpow_rpow_atTop (b:ℝ) (by norm_num : (0:ℝ)<1/10)).tendsto_div_nhds_zero.comp hn).const_mul (3^b+1)
  rw [mul_zero] at hsm
  refine ⟨tendsto_nat_ceil_atTop.comp hp,hcap,?_,?_⟩
  · filter_upwards [hcap,hsm.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop (0:ℕ)] with n h hh hn'
    have hx : (0:ℝ)<n := by exact_mod_cast hn'
    change (3^b+1)*((Real.log n)^(b:ℝ)/(n:ℝ)^(1/10:ℝ))<1 at hh
    rw [Real.rpow_natCast,←mul_div_assoc,div_lt_one (Real.rpow_pos_of_pos hx _)] at hh
    have hg := (h.trans hh.le).trans (Nat.le_ceil ((n:ℝ)^(1/10:ℝ)))
    exact_mod_cast hg
  · filter_upwards [hw.eventually (eventually_ge_atTop (1:ℝ))] with n h
    exact Nat.le_ceil _

#print axioms head_parameters
end
end AsalSecim.UpperPhase
