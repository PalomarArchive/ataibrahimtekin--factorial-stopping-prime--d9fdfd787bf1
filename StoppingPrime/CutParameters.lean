module

public import StoppingPrime.LowerEstimate

@[expose] public section

namespace AsalSecim.UpperCut
open Filter HalfApprox PrimeSums Bands
open scoped Topology
noncomputable section

/-- Express the common Vaughan cutoff using the original paperK.
Then both floor endpoints are controlled by integer multiplication. -/
theorem paper_cube_room : ∀ᶠ n:ℕ in atTop, 8*paperK n^7≤n := by
  filter_upwards [paperK_tendsto.eventually (eventually_ge_atTop 32),eventually_ge_atTop 1] with n hK hn
  let K := paperK n
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hv := Real.one_le_rpow hN (by norm_num : (0:ℝ)≤1/10)
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) (1/10:ℝ))
  change (K:ℝ)<(n:ℝ)^(1/10:ℝ)+1 at hceil
  have hten := pow_le_pow_left₀ (Nat.cast_nonneg K : 0≤(K:ℝ))
    (show (K:ℝ)≤2*(n:ℝ)^(1/10:ℝ) by linarith) 10
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg n)] at hten
  norm_num at hten
  have h32 : (32:ℝ)≤K := by exact_mod_cast hK
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) h32 3
  norm_num at h3
  have h7 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg K : 0≤(K:ℝ)) 7)
  exact_mod_cast (show 8*(K:ℝ)^7≤n by nlinarith only [hten,h7,pow_nonneg (Nat.cast_nonneg K : 0≤(K:ℝ)) 7])

theorem log_cost_le_K (B : ℕ) (C : ℝ) :
    ∀ᶠ n:ℕ in atTop, C*Wt n^B≤paperK n := by
  have H := (log_frequency_weight B (1/10) (by norm_num)).const_mul C
  rw [mul_zero] at H
  filter_upwards [H.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1] with n hh hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  change C*(Wt n^B*(n:ℝ)^(-(1/10:ℝ)))<1 at hh
  rw [Real.rpow_neg hp.le] at hh
  have h := (div_lt_one (Real.rpow_pos_of_pos hp (1/10:ℝ))).mp
    (show C*Wt n^B/(n:ℝ)^(1/10:ℝ)<1 by simpa only [div_eq_mul_inv,mul_assoc] using hh)
  exact h.le.trans (Nat.le_ceil _)

theorem upper_parameters (J : ℕ→ℕ) (hJ : ∀ᶠ n:ℕ in atTop,Wt n^64≤(J n:ℝ)) :
    ∀ᶠ n:ℕ in atTop, ∀ k:ℤ, k≠0 → |(k:ℝ)|≤2*(smoothingOrder n^2:ℕ) →
    let U := paperK n^2
    let L := sliceEnd n
    let R := ⌊(n:ℝ)/(2*(J n:ℝ))⌋₊
    let X := |-(n:ℝ)/2*k|
    3≤U ∧ 4*U^3≤L ∧ 16*X≤(L:ℝ)*U ∧ (R:ℝ)*(Wt n^32)^2≤X ∧ 2*Wt n^32≤(U:ℝ) := by
  filter_upwards [hJ,paper_cube_room,log_cost_le_K 6 1184,log_cost_le_K 32 2,
    paperK_tendsto.eventually (eventually_ge_atTop 3),eventually_ge_atTop 1] with n hJ hc hcost hT hk hn
  intro k hk0 hkSize
  dsimp only
  let K := paperK n
  let L := sliceEnd n
  have hK : (0:ℝ)<K := by exact_mod_cast (show 0<K by dsimp [K]; omega)
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hW := (smooth_degree_bounds n hn).1
  change 1≤Wt n at hW
  have hJp : (0:ℝ)<J n := (pow_pos (zero_lt_one.trans_le hW) 64).trans_le hJ
  have hL : 4*(K^2)^3≤L := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0<2*(K:ℝ))).mpr
    push_cast
    have h : 8*(K:ℝ)^7≤n := by exact_mod_cast hc
    linarith only [show 4*((K:ℝ)^2)^3*(2*K)=8*K^7 by ring,h]
  have floorlt := Nat.lt_floor_add_one ((n:ℝ)/(2*(K:ℝ)))
  change (n:ℝ)/(2*K)<(L:ℝ)+1 at floorlt
  have hnL := (div_lt_iff₀ (by positivity : 0<2*(K:ℝ))).mp floorlt
  have hl1 : (1:ℝ)≤L := by exact_mod_cast (show 1≤L by have : 0<K:=by dsimp [K]; omega
                                                       have : 0<4*(K^2)^3 := by positivity
                                                       omega)
  have hbound := (smooth_degree_bounds n hn).2.2.2.1
  change 4*((smoothingOrder n^2:ℕ):ℝ)+1≤37*Wt n^6 at hbound
  have hcoef : 32*|(k:ℝ)|≤K := by
    change |(k:ℝ)|≤2*((smoothingOrder n^2:ℕ):ℝ) at hkSize
    linarith only [hkSize,hbound,hcost,Nat.cast_nonneg (smoothingOrder n^2) (α:=ℝ)]
  have hk1 : (1:ℝ)≤|(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have he : |-(n:ℝ)/2*k|=(n:ℝ)/2*|(k:ℝ)| := by rw [abs_mul,abs_div,abs_neg,abs_of_nonneg hN.le]; norm_num
  have hr := Nat.floor_le (div_nonneg hN.le (show (0:ℝ)≤2*J n by positivity))
  have hR := (le_div_iff₀ (by positivity : (0:ℝ)<2*J n)).mp hr
  rw [he]
  refine ⟨by nlinarith only [hk,Nat.mul_self_le_mul_self hk],hL,?_,?_,?_⟩
  · push_cast
    have hkL : 2*(K:ℝ)≤2*K*L := by nlinarith only [mul_le_mul_of_nonneg_left hl1 hK.le]
    have hn' : (n:ℝ)≤4*K*L := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hcoef hN.le, mul_le_mul_of_nonneg_right hn' hK.le]
  · have hpow : (Wt n^32)^2=Wt n^64 := by ring
    rw [hpow]
    nlinarith only [mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg ⌊(n:ℝ)/(2*(J n:ℝ))⌋₊ : (0:ℝ)≤_),
      hR,mul_le_mul_of_nonneg_left hk1 hN.le]
  · push_cast
    have hK1 : (1:ℝ)≤K := by exact_mod_cast (show 1≤K by dsimp [K]; omega)
    exact hT.trans (by nlinarith only [mul_le_mul_of_nonneg_right hK1 hK.le])

#print axioms paper_cube_room
#print axioms log_cost_le_K
#print axioms upper_parameters
end
end AsalSecim.UpperCut
