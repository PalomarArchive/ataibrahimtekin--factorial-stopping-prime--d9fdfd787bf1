module

public import StoppingPrime.UpperRange
public import PrimeNumberTheoremAnd.MediumPNT

@[expose] public section

namespace AsalSecim.UpperPhase
open Filter Asymptotics
open scoped Topology
noncomputable section

theorem exp_log_power (a c : ℝ) (ha : 0<a) (hc : 0<c) (k : ℕ) :
    Tendsto (fun x:ℝ => Real.log x^k*Real.exp (-c*(Real.log x)^a)) atTop (𝓝 0) := by
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k:ℝ)/a) c hc).comp
    ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  change ((Real.log x)^a)^((k:ℝ)/a)*_ = _
  rw [←Real.rpow_mul (Real.log_nonneg hx),show a*((k:ℝ)/a)=k by field_simp,Real.rpow_natCast]
  rfl

theorem theta_log_power_of_psi (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (hp : (Chebyshev.psi-id) =O[atTop] (fun x:ℝ => x*Real.exp (-c*(Real.log x)^a))) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x:ℝ in atTop, |Chebyshev.theta x-x|≤C*x/(Real.log x)^k := by
  obtain ⟨C,hC,hp'⟩ := hp.exists_pos
  have he := (exp_log_power a c ha hc k).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hs := (isLittleO_log_rpow_rpow_atTop (k+1) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hsm := hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  refine ⟨C+2,by linarith,?_⟩
  filter_upwards [hp'.bound,he,hsm,eventually_gt_atTop (1:ℝ)] with x hψ h₁ h₂ hx
  have hx0 : 0<x := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  change ‖Chebyshev.psi x-x‖≤C*‖x*Real.exp (-c*(Real.log x)^a)‖ at hψ
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le)] at hψ
  change Real.log x^k*Real.exp (-c*(Real.log x)^a)<1 at h₁
  change (Real.log x)^((k:ℝ)+1)/x^(1/2:ℝ)<1 at h₂
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by norm_num] at h₂
  rw [Real.rpow_natCast,←Real.sqrt_eq_rpow] at h₂
  have ht := (div_lt_one (Real.sqrt_pos.mpr hx0)).mp h₂
  have hd := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx.le
  have htri := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
  rw [abs_sub_comm (Chebyshev.psi x) (Chebyshev.theta x)] at hd
  apply (le_div_iff₀ (pow_pos hlog k)).mpr
  have hθ := mul_le_mul_of_nonneg_right (htri.trans (add_le_add hd hψ)) (pow_nonneg hlog.le k)
  have h₃ := mul_le_mul_of_nonneg_left ht.le (Real.sqrt_nonneg x)
  have h₄ := mul_le_mul_of_nonneg_left h₁.le (mul_nonneg hC.le hx0.le)
  rw [pow_succ] at h₃
  nlinarith only [hθ,h₃,h₄,hx0.le,Real.sq_sqrt hx0.le]

#print axioms theta_log_power_of_psi
end
end AsalSecim.UpperPhase
namespace AsalSecim.UpperPhase
open Filter Asymptotics
theorem upper_theta_any_power (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x:ℝ in atTop, |Chebyshev.theta x-x|≤C*x/(Real.log x)^k := by
  obtain ⟨c,hc,hh⟩ := MediumPNT
  exact theta_log_power_of_psi (1/10) c (by norm_num) hc hh k
#print axioms MediumPNT
#print axioms upper_theta_any_power
end AsalSecim.UpperPhase

namespace AsalSecim.UpperPhase
open Filter Finset
open scoped Topology
noncomputable section

theorem polylog_head (H : ℕ→ℕ) (B : ℕ) (D : ℝ) (hD : 0< D)
    (hH : ∀ᶠ n:ℕ in atTop,(H n:ℝ)≤ D*(Real.log n)^B) :
    Tendsto (fun n:ℕ => (∑ j∈range (H n),oddBlock n j)-(harmonic (H n):ℝ)/2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hθ⟩ := upper_theta_any_power (B+1)
  let J := C*2^(B+1)
  have hJ : 0< J := by dsimp [J]; positivity
  have hnlim : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hnlim
  have hM := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hnlim
  obtain ⟨A,ha⟩ := eventually_atTop.mp hθ
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hnlim).const_mul (2*D)
  rw [mul_zero] at hsmall
  have herr := (tendsto_inv_atTop_zero.comp hl).const_mul (2*D*J)
  rw [mul_zero] at herr
  apply squeeze_zero_norm' _ herr
  filter_upwards [hH,hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hM.eventually (eventually_ge_atTop A),
    eventually_ge_atTop (2:ℕ)] with n hcap hh hnA hn
  have h1 : (1:ℝ)< n := by exact_mod_cast (show 1< n by omega)
  have hx := zero_lt_one.trans h1
  have hlog := Real.log_pos h1
  have hhalf := Real.rpow_pos_of_pos hx (1/2:ℝ)
  change (n:ℝ)^(1/2:ℝ)≥ A at hnA
  change 2*D*((Real.log n)^(B:ℝ)/(n:ℝ)^(1/2:ℝ))<1 at hh
  rw [Real.rpow_natCast,←mul_div_assoc,div_lt_one hhalf] at hh
  have hhi : 2*(H n:ℝ)≤(n:ℝ)^(1/2:ℝ) := by linarith
  let e := J/(Real.log n)^(B+1)
  have he : 0≤ e := by dsimp [e]; positivity
  have hb := upper_head_total n (H n) (by omega) e he (fun d hd hd' => by
    let x := (n:ℝ)/d
    have hd0 : (0:ℝ)< d := by exact_mod_cast hd
    have hd1 : (d:ℝ)≤2*H n := by exact_mod_cast hd'
    have hcut : (n:ℝ)^(1/2:ℝ)≤ x := by
      apply (le_div_iff₀ hd0).mpr
      have hh' := mul_le_mul_of_nonneg_left (hd1.trans hhi) hhalf.le
      rw [←Real.rpow_add hx,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one] at hh'
      exact hh'
    have hcmp := Real.log_le_log hhalf hcut
    rw [Real.log_rpow hx] at hcmp
    have hc := ha x (hnA.trans hcut)
    apply hc.trans
    have hxp : 0< x := hhalf.trans_le hcut
    change C*x/(Real.log x)^(B+1)≤ J/(Real.log n)^(B+1)*x
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (pow_pos (by linarith : 0< Real.log x) _) (pow_pos hlog _)]
    have hfactor := pow_le_pow_left₀ hlog.le (by linarith : Real.log n≤2*Real.log x) (B+1)
    rw [mul_pow] at hfactor
    dsimp [J]; nlinarith only [mul_le_mul_of_nonneg_left hfactor (mul_nonneg hC.le hxp.le)])
  rw [Real.norm_eq_abs]
  apply hb.trans
  calc
    _ ≤ 2*(D*(Real.log n)^B)*e := by gcongr
    _ = _ := by change 2*(D*(Real.log n)^B)*(J/(Real.log n)^(B+1))=2*D*J*(Real.log n)⁻¹
                rw [pow_succ]; field_simp <;> ring

#print axioms polylog_head
end
end AsalSecim.UpperPhase
