module

public import StoppingPrime.LowerEstimate

@[expose] public section

namespace AsalSecim
open Finset
noncomputable section

/-- Subtract the two exact upper prime windows before taking the limit.
Only the factorial error on the open-left, closed-right difference remains. -/
theorem high_tail_residual (n b : ℕ) (y z : ℝ) (hy : 0≤y) (hyz : y≤z)
    (hz : ⌊z⌋₊≤n) (hb : b≤⌊y⌋₊) (hbase : 0<⌊y⌋₊) (hn : 0<n)
    (hc : ∀ p : ℕ, ⌊y⌋₊<p → n<p^3) :
    |(high n b y-high n b z)/(n:ℝ)-
      (parityWindow n ⌊y⌋₊ ⌊z⌋₊+ThetaWindow.mass ⌊y⌋₊ (⌊z⌋₊-⌊y⌋₊)/2)| ≤
      (((⌊z⌋₊-⌊y⌋₊:ℕ):ℝ)/n+1/(⌊y⌋₊:ℝ))*Real.log (⌊z⌋₊:ℝ) := by
  let L := ⌊y⌋₊
  let R := ⌊z⌋₊
  have hlr : L≤R := Nat.floor_mono hyz
  have he : high n b y-high n b z=low n b z-low n b y := by
    linarith only [split_exact n b y, split_exact n b z]
  rw [he,low_floor_sum n b z (hy.trans hyz) hz,low_floor_sum n b y hy (hlr.trans hz)]
  change |((∑ p∈range (R+1),primeTerm n b p)-(∑ p∈range (L+1),primeTerm n b p))/(n:ℝ)-
      (parityWindow n L R+ThetaWindow.mass L (R-L)/2)|≤_
  rw [show R+1=(L+1)+(R-L) by omega,sum_range_add,add_sub_cancel_left]
  have h := lower_normalized_error n L (R-L) hn hbase (fun p hp _ _ => hc p hp)
  rw [show L+(R-L)=R by omega] at h
  apply le_trans (le_of_eq ?_) h
  apply congrArg abs
  rw [sub_eq_iff_eq_add]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  apply (div_eq_iff hn').mpr
  rw [add_mul,div_mul_cancel₀ _ hn']
  unfold parityWindow ThetaWindow.mass
  rw [Finset.sum_div,←Finset.sum_add_distrib,Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl; intro i hi
  rw [show L+1+i=L+i+1 by omega,mul_comm _ (n:ℝ)]
  have hp : L<L+i+1 := by omega
  exact primeTerm_decompose n b (L+i+1) (Nat.lt_of_le_of_lt hb hp) (hc _ hp)

#print axioms high_tail_residual
end
end AsalSecim

namespace AsalSecim.UpperPhase
open Filter Bands
open scoped Topology
noncomputable section

theorem upper_rounding (H : ℕ→ℕ) (hH : ∀ᶠ n in atTop, Wt n^2≤(H n:ℝ))
    (ho : ∀ᶠ n in atTop,H n≤paperK n) (t : ℝ) (ht : 1<t) :
    Tendsto (fun n:ℕ =>
      let L := sliceEnd n
      let y := (n:ℝ)/(2*(paperK n:ℝ))
      let z := (n:ℝ)/(2*(H n:ℝ))
      let R := ⌊z⌋₊
      (high n ⌊t*scale n⌋₊ y-high n ⌊t*scale n⌋₊ z)/(n:ℝ)-
      (parityWindow n L R+ThetaWindow.mass L (R-L)/2)) atTop (𝓝 0) := by
  have hnlim : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n:ℕ => 2*(n:ℝ)) atTop atTop := hnlim.const_mul_atTop (by norm_num)
  have hw : Tendsto Wt atTop atTop := tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h2)
  have hnlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp hnlim
  have hh := (tendsto_inv_atTop_zero.comp hw).add hnlog
  rw [add_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [hH,ho,slice_geometry 0 (by norm_num) (by norm_num),paperK_geometry t ht,
    power_le_floor_power (1/3) (1/2-0) (by norm_num) (by norm_num),eventually_ge_atTop (1:ℕ)]
      with n hJ hJK gs g hpow hn
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hW := (smooth_degree_bounds n hn).1
  change 1≤Wt n at hW
  have hW' := zero_lt_one.trans_le hW
  have hH1 := (one_le_pow₀ hW).trans hJ
  have hHpos := zero_lt_one.trans_le hH1
  have hK := (Real.rpow_pos_of_pos hN (1/10:ℝ)).trans_le (Nat.le_ceil _)
  let y := (n:ℝ)/(2*(paperK n:ℝ))
  let z := (n:ℝ)/(2*(H n:ℝ))
  let L := sliceEnd n
  let R := ⌊z⌋₊
  have hy : 0≤y := by dsimp [y]; positivity
  have hz : 0≤z := by dsimp [z]; positivity
  have he : y≤z := by
    apply div_le_div_of_nonneg_left hN.le (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJK) (by norm_num)
  have hRn : R≤n := Nat.floor_le_of_le (div_le_self hN.le (by linarith : 1≤2*(H n:ℝ)))
  have hL : (n:ℝ)^(1/3:ℝ)≤(L:ℝ) := hpow.trans (Nat.cast_le.mpr gs.2.1)
  have hx := Real.rpow_pos_of_pos hN (1/3:ℝ)
  have hl := hx.trans_le hL
  have hLR : L≤R := Nat.floor_mono he
  have hRpos : (0:ℝ)<R := hl.trans_le (Nat.cast_le.mpr hLR)
  have hpos : 0<L := by exact_mod_cast hl
  have hb := high_tail_residual n ⌊t*scale n⌋₊ y z hy he hRn (Nat.le_floor g.2.1) hpos (by omega)
    (fun p hp => gs.2.2.2 p (lt_of_le_of_lt gs.2.1 hp))
  rw [Real.norm_eq_abs]
  apply hb.trans
  change (((R-L:ℕ):ℝ)/(n:ℝ)+1/(L:ℝ))*Real.log (R:ℝ)≤(Wt n)⁻¹+Real.log n/(n:ℝ)^(1/3:ℝ)
  have hr := Nat.floor_le hz
  change (R:ℝ)≤(n:ℝ)/(2*(H n:ℝ)) at hr
  have hlog := Real.log_le_log hRpos (Nat.cast_le.mpr hRn)
  have hg : Real.log n≤Wt n := by
    unfold Wt; have := Real.log_le_log hN (show (n:ℝ)≤2*n by linarith); linarith
  have hd : ((R-L:ℕ):ℝ)/(n:ℝ)≤1/(2*(H n:ℝ)) := by
    rw [div_le_div_iff₀ hN (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le R L)) (by positivity)).trans
      ((le_div_iff₀ (by positivity)).mp hr)
  have htop := mul_le_mul hd (hlog.trans hg) (Real.log_natCast_nonneg R) (by positivity)
  have hbot := mul_le_mul (one_div_le_one_div_of_le hx hL) hlog (Real.log_natCast_nonneg R) (by positivity)
  rw [add_mul]
  apply add_le_add (htop.trans ?_) (by convert hbot using 1 <;> ring)
  rw [one_div_mul_eq_div,inv_eq_one_div,div_le_div_iff₀ (by positivity) hW',one_mul]
  nlinarith only [hJ,hHpos.le]

#print axioms upper_rounding
end
end AsalSecim.UpperPhase
