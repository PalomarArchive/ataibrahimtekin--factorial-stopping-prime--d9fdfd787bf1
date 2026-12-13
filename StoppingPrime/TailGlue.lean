module

public import StoppingPrime.PrimeFrequency

@[expose] public section

namespace AsalSecim.UpperPhase
open Filter Finset
open scoped Topology
noncomputable section

theorem mass_prefix (b r : ℕ) :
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

def cutAt (n j : ℕ) : ℝ := (n:ℝ)/(2*(j:ℝ))

theorem harmonic_prime_tail_balance (H K : ℕ→ℕ)
    (hH : Tendsto H atTop atTop) (hK : Tendsto K atTop atTop)
    (hY : Tendsto (fun n => cutAt n (K n)) atTop atTop)
    (ho : ∀ᶠ n in atTop, H n≤K n) :
    Tendsto (fun n => ThetaWindow.mass ⌊cutAt n (K n)⌋₊ (⌊cutAt n (H n)⌋₊-⌊cutAt n (K n)⌋₊) -
      ((harmonic (K n):ℝ)-(harmonic (H n):ℝ))) atTop (𝓝 0) := by
  have ep := hH.eventually (eventually_gt_atTop (0:ℕ))
  have eo : ∀ᶠ n in atTop, cutAt n (K n)≤cutAt n (H n) := by
    filter_upwards [ho,ep] with n h p
    unfold cutAt
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
  have pm := Darboux.unrestricted_prime_window _ _ hY (tendsto_atTop_mono' atTop eo hY)
  have hm := (Real.tendsto_harmonic_sub_log.comp hK).sub (Real.tendsto_harmonic_sub_log.comp hH)
  rw [sub_self] at hm
  have result := pm.sub hm
  rw [sub_zero] at result
  apply result.congr'
  filter_upwards [ep,ho,eo,eventually_gt_atTop (0:ℕ)] with n hp hk he hn
  have hpr : (0:ℝ)<H n := by exact_mod_cast hp
  have hkr : (0:ℝ)<K n := by exact_mod_cast hp.trans_le hk
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  rw [mass_prefix,Nat.add_sub_of_le (Nat.floor_mono he)]
  change _ - Real.log (cutAt n (H n)/cutAt n (K n)) -
    (((harmonic (K n):ℝ)-Real.log (K n))-((harmonic (H n):ℝ)-Real.log (H n)))=_
  rw [show cutAt n (H n)/cutAt n (K n)=(K n:ℝ)/H n by unfold cutAt; field_simp,
    Real.log_div hkr.ne' hpr.ne']
  ring

#print axioms harmonic_prime_tail_balance
end
end AsalSecim.UpperPhase
namespace AsalSecim.UpperPhase
open Filter
open scoped Topology
noncomputable section

theorem high_from_head_and_tail (H : ℕ→ℕ) (hp : Tendsto H atTop atTop)
    (ho : ∀ᶠ n in atTop,H n≤paperK n)
    (hhead : Tendsto (fun n:ℕ => (∑ j∈Finset.range (H n),oddBlock n j)-(harmonic (H n):ℝ)/2) atTop (𝓝 0))
    (hD : ∀ t : ℝ, 1<t → Tendsto (fun n:ℕ =>
      (high n ⌊t*scale n⌋₊ (cutAt n (paperK n))-high n ⌊t*scale n⌋₊ (cutAt n (H n)))/(n:ℝ)-
      ThetaWindow.mass ⌊cutAt n (paperK n)⌋₊ (⌊cutAt n (H n)⌋₊-⌊cutAt n (paperK n)⌋₊)/2) atTop (𝓝 0)) :
    HighPrimeEstimate paperK := by
  have hn : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hY : Tendsto (fun n:ℕ => cutAt n (paperK n)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (Real.tendsto_sqrt_atTop.comp hn)
    filter_upwards [paperK_geometry 2 (by norm_num)] with n hn'
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by unfold cutAt; positivity, hn'.2.2⟩
  have hmass := (harmonic_prime_tail_balance H paperK hp paperK_tendsto hY ho).div_const 2
  rw [zero_div] at hmass
  intro t ht
  have hsum := ((hD t ht).add hhead).add hmass
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [ho,hp.eventually (eventually_gt_atTop (0:ℕ)),paperK_geometry t ht] with n h p g
  have hcut : cutAt n (paperK n)≤cutAt n (H n) := by
    unfold cutAt
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
  have hsq := g.2.2.trans (pow_le_pow_left₀ (by unfold cutAt; positivity) hcut 2)
  have hblock := exact_high_blocks (b:=⌊t*scale n⌋₊) p (g.2.1.trans hcut) hsq
  change (_-_)/_ - _/2 + ((∑ j∈Finset.range (H n),oddBlock n j)-(harmonic (H n):ℝ)/2) + (_-_)/2 = _
  change high n ⌊t*scale n⌋₊ (cutAt n (H n))/(n:ℝ)=_ at hblock
  rw [←hblock]
  change (_-_)/_ - _/2 + (high n ⌊t*scale n⌋₊ (cutAt n (H n))/(n:ℝ)-_/2) + (_-_)/2 =
    high n ⌊t*scale n⌋₊ (cutAt n (paperK n))/(n:ℝ)-(harmonic (paperK n):ℝ)/2
  ring

#print axioms high_from_head_and_tail
end
end AsalSecim.UpperPhase
