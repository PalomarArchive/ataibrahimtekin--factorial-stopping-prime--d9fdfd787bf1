module

public import StoppingPrime.LowerEstimate

@[expose] public section

namespace AsalSecim.UpperCut
open Filter Finset HalfApprox PrimeSums Bands
open scoped Topology
noncomputable section

def upperCost : ℝ :=
  3*(1+(Real.log 2)⁻¹)^2*(24*(1/2+Real.pi/8)+Real.sqrt (4+8*(3+5*Real.pi)))
def upperRate (n : ℕ) := upperCost/(Wt n)^13

theorem budget_to_rate (n R : ℕ) (hn : 1≤n) (hr : 0<R) (hRn : R≤n) :
    3*((dyadic R:ℝ)+1)^2*((1+Real.log (2*(R:ℝ)))*
      (24*(1/2+Real.pi/8)/(Wt n^32)^2+
         Real.sqrt ((4+8*(3+5*Real.pi))/(Wt n^32)))) ≤ upperRate n := by
  let W := Wt n
  have hw := (smooth_degree_bounds n hn).1
  change 1≤W at hw
  have hp := zero_lt_one.trans_le hw
  let C : ℝ := 24*(1/2+Real.pi/8)
  let S := Real.sqrt (4+8*(3+5*Real.pi))
  have hc : 0<C := by dsimp [C]; positivity
  have hs : 0≤S := Real.sqrt_nonneg _
  have hdy := dyadic_size R n hRn hn
  change _≤(1+(Real.log 2)⁻¹)*W at hdy
  have hlog := Real.log_le_log (by positivity : 0<2*(R:ℝ))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hRn : (R:ℝ)≤n) (by norm_num : (0:ℝ)≤2))
  have h1 : 1+Real.log (2*(R:ℝ))≤W := by dsimp [W,Wt]; linarith
  have h2 : C/(W^32)^2≤C/W^16 := by
    rw [←pow_mul]; exact div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_right₀ hw (by decide))
  have he : Real.sqrt ((4+8*(3+5*Real.pi))/W^32)=S/W^16 := by
    rw [Real.sqrt_div (by positivity),show W^32=(W^16)^2 by ring, Real.sqrt_sq (by positivity)]
  change 3*((dyadic R:ℝ)+1)^2*((1+Real.log (2*(R:ℝ)))*(C/(W^32)^2+_))≤_
  rw [he]
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hlogR := Real.log_nonneg (show (1:ℝ) ≤ 2*R by linarith)
  have hpositive : 0 ≤ 1+Real.log (2*(R:ℝ)) := by linarith
  calc
    _ ≤ 3*((1+(Real.log 2)⁻¹)*W)^2*(W*(C/W^16+S/W^16)) := by gcongr <;> positivity
    _ = _ := by change _ = (3*(1+(Real.log 2)⁻¹)^2*(C+S))/W^13
                field_simp

theorem aggregate_rate_zero :
    Tendsto (fun n:ℕ => (4*((smoothingOrder n^2:ℕ):ℝ)+1)*upperRate n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n:ℕ => 2*(n:ℝ)) atTop atTop := hn.const_mul_atTop (by norm_num)
  have hw : Tendsto Wt atTop atTop := tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h2)
  have hz := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 7≠0)).comp hw)).const_mul (37*upperCost)
  rw [mul_zero] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have H := (smooth_degree_bounds n hn).1
    change 1≤Wt n at H
    have hh := zero_lt_one.trans_le H
    dsimp [upperRate,upperCost]; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have H := smooth_degree_bounds n hn
    have hp : 0<Wt n := zero_lt_one.trans_le H.1
    have hcost : 0≤upperCost := by dsimp [upperCost]; positivity
    change _ ≤ (37*upperCost)*(Wt n^7)⁻¹
    apply (mul_le_mul_of_nonneg_right H.2.2.2.1 (show 0≤upperRate n by dsimp [upperRate]; positivity)).trans_eq
    change 37*Wt n^6*(upperCost/Wt n^13)=_
    field_simp

#print axioms budget_to_rate
#print axioms aggregate_rate_zero
end
end AsalSecim.UpperCut
