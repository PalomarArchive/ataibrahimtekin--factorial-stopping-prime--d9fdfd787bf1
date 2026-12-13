module

public import StoppingPrime.PolyHead3
public import StoppingPrime.GeneralHead
public import StoppingPrime.TailGlue
public import StoppingPrime.TailResidual
public import StoppingPrime.TailSmooth
public import StoppingPrime.UpperFrequency
public import StoppingPrime.CutParameters
public import StoppingPrime.ErrorLimit

@[expose] public section

namespace AsalSecim.UpperPhase
open Filter Finset HalfApprox Bands UpperCut PrimeSums ArithmeticFunction
open scoped Topology
noncomputable section

theorem final_parity (H : ℕ→ℕ) (hJ : ∀ᶠ n in atTop,Wt n^64≤(H n:ℝ))
    (ho : ∀ᶠ n in atTop,H n≤paperK n) :
    Tendsto (fun n => parityWindow n (sliceEnd n) ⌊cutAt n (H n)⌋₊) atTop (𝓝 0) := by
  let R := fun n => ⌊cutAt n (H n)⌋₊
  have hnlim : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hy : ∀ᶠ n:ℕ in atTop, (n:ℝ)^(1/2:ℝ)≤cutAt n (paperK n) := by
    filter_upwards [paperK_geometry 2 (by norm_num)] with n g
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by dsimp [cutAt]; positivity,g.2.2⟩
  have hL : Tendsto sliceEnd atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_atTop_mono' atTop hy ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hnlim))
  have hwin : ∀ᶠ n:ℕ in atTop, 0<R n ∧ R n≤n := by
    filter_upwards [eventually_ge_atTop 1,hJ,ho,hL.eventually (eventually_gt_atTop 0)] with n hn hj horder hl
    have hw := (smooth_degree_bounds n hn).1
    have H1 : (1:ℝ)≤H n := (one_le_pow₀ hw).trans hj
    have hp := zero_lt_one.trans_le H1
    have hlr : sliceEnd n≤R n := by
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr horder) (by norm_num)
    exact ⟨hl.trans_le hlr,Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) (by linarith : 1≤2*(H n:ℝ)))⟩
  have haux : ∀ᶠ n:ℕ in atTop, scale n≤((sliceEnd n+1:ℕ):ℝ) ∧ n<(sliceEnd n+1)^2 := by
    filter_upwards [hy,eventually_ge_atTop 1] with n hy hn
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have endp : (n:ℝ)^(1/2:ℝ)<((sliceEnd n+1:ℕ):ℝ) := by
      push_cast; exact hy.trans_lt (Nat.lt_floor_add_one _)
    refine ⟨(Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/3:ℝ)≤1/2)).trans endp.le,?_⟩
    rw [←Real.sqrt_eq_rpow] at endp
    have hs := pow_lt_pow_left₀ endp (Real.sqrt_nonneg _) (by norm_num : 2≠0)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    exact_mod_cast hs
  apply upper_parity_from_modes sliceEnd R upperRate hL (hwin.mono fun _ h => h.2)
    (haux.mono fun _ h => h.1) (haux.mono fun _ h => h.2)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0<Wt n := zero_lt_one.trans_le (smooth_degree_bounds n hn).1
    unfold upperRate upperCost; positivity
  · exact aggregate_rate_zero
  · filter_upwards [upper_parameters H hJ,hwin,eventually_ge_atTop 1] with n h hw hn
    intro u hu v hv k hk
    obtain ⟨hnz,hkI⟩ := mem_erase.mp hk
    change k∈Icc (-((2*smoothingOrder n^2:ℕ):ℤ)) ((2*smoothingOrder n^2:ℕ):ℤ) at hkI
    have hbounds := mem_Icc.mp hkI
    have hsize : |(k:ℝ)|≤2*(smoothingOrder n^2:ℕ) := by
      rw [abs_le]; exact ⟨by exact_mod_cast hbounds.1,by exact_mod_cast hbounds.2⟩
    obtain ⟨hu3,hl,hx,hr,ht⟩ := h k hnz hsize
    have hW : 0<Wt n := zero_lt_one.trans_le (smooth_degree_bounds n hn).1
    exact (uniform_upper_frequency _ _ _ _ hu3 hw.1 hl (pow_pos hW _) ht u v hu hv _ hx hr).trans
      (budget_to_rate n _ hn hw.1 hw.2)

theorem high_unconditional : HighPrimeEstimate paperK := by
  let H := headCut 64
  obtain ⟨hp,hcap,ho,hJ⟩ := head_parameters 64 (by norm_num)
  have hh := polylog_head H 64 (3^64+1) (by positivity) hcap
  have hz := final_parity H hJ ho
  apply high_from_head_and_tail H hp ho hh
  intro t ht
  have hsmall : ∀ᶠ n in atTop, Wt n^2≤(H n:ℝ) := by
    filter_upwards [hJ,eventually_ge_atTop 1] with n hj hn
    exact (pow_le_pow_right₀ (smooth_degree_bounds n hn).1 (by norm_num : 2≤64)).trans hj
  have hlim := (upper_rounding H hsmall ho t ht).add hz
  rw [add_zero] at hlim
  apply hlim.congr
  intro n
  change ((high n ⌊t*scale n⌋₊ (cutAt n (paperK n))-high n ⌊t*scale n⌋₊ (cutAt n (H n)))/(n:ℝ)-
      (parityWindow n (sliceEnd n) ⌊cutAt n (H n)⌋₊+ThetaWindow.mass (sliceEnd n) (⌊cutAt n (H n)⌋₊-sliceEnd n)/2))+
      parityWindow n (sliceEnd n) ⌊cutAt n (H n)⌋₊=
      (high n ⌊t*scale n⌋₊ (cutAt n (paperK n))-high n ⌊t*scale n⌋₊ (cutAt n (H n)))/(n:ℝ)-
      ThetaWindow.mass (sliceEnd n) (⌊cutAt n (H n)⌋₊-sliceEnd n)/2
  ring

theorem stop_unconditional : StopLimit ∧ ExistsEventually :=
  stop_from_upper_only high_unconditional

theorem asil_asal_limiti :
    Filter.Tendsto (fun n : ℕ => (lastPrime n : ℝ) / (n : ℝ)^(1/3 : ℝ))
      Filter.atTop (𝓝 (Real.exp (Real.eulerMascheroniConstant + 2/3)/2)) ∧
    (∀ᶠ n : ℕ in Filter.atTop, ∃ p, stop n = some p ∧ p ∈ candidates n) :=
  stop_unconditional

#check @Bands.low_unconditional
#check @high_unconditional
#check @asil_asal_limiti
#print axioms Bands.low_unconditional
#print axioms high_unconditional
#print axioms stop_unconditional
#print axioms asil_asal_limiti
end
end AsalSecim.UpperPhase
