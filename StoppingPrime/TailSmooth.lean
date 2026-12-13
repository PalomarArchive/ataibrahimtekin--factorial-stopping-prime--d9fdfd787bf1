module

public import StoppingPrime.LowerEstimate

@[expose] public section
namespace AsalSecim.HalfApprox
open Filter Finset PrimeSums Bands ArithmeticFunction
open scoped Topology
noncomputable section
theorem upper_boundary_vanishes (L R : ℕ→ℕ)
    (hR : ∀ᶠ n:ℕ in atTop, R n ≤ n)
    (hL : ∀ᶠ n:ℕ in atTop, scale n ≤ ((L n+1:ℕ):ℝ)) :
    Tendsto (fun n => weightedWindow n (L n) (R n)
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
  · filter_upwards [hR,hL,eventually_ge_atTop (1:ℕ)] with n hg hbase hn
    apply (window_boundary n _ _ _ (by omega) hg (Nat.zero_lt_succ _)).trans
    apply add_le_add
    · have hsc : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hsc hbase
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


theorem upper_parity_from_modes (L R : ℕ→ℕ) (E : ℕ→ℝ)
    (hL : Tendsto L atTop atTop) (hR : ∀ᶠ n in atTop,R n≤n)
    (hB : ∀ᶠ n in atTop,scale n≤((L n+1:ℕ):ℝ))
    (hP : ∀ᶠ n in atTop,n<(L n+1)^2)
    (hE : ∀ᶠ n in atTop, 0≤E n)
    (hlim : Tendsto (fun n:ℕ => (4*((smoothingOrder n^2:ℕ):ℝ)+1)*E n) atTop (𝓝 0))
    (hf : ∀ᶠ n:ℕ in atTop,∀ u≥L n, ∀ v≤R n, ∀ k∈(indices (2*smoothingOrder n^2)).erase 0,
       ‖freqWindow vonMangoldt u v (-(n:ℝ)/2*k) 0‖≤E n) :
    Tendsto (fun n => parityWindow n (L n) (R n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => signedVM (smoothingOrder n^2) n (L n) (R n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hE,hP,hf] with n e p f
    have h := first_signed_block _ _ _ _ _ e f
    simpa only [Real.norm_eq_abs,Nat.div_eq_of_lt p,zero_add,Nat.cast_one,one_mul] using h
  have hp := prime_to_vonMangoldt L R targetWeight hL (fun n d => (signed_bound _ n d).trans (by norm_num))
  have hs' : Tendsto (fun n => seriesWindow vonMangoldt (L n) (R n) (targetWeight n)) atTop (𝓝 0) := by
    apply hs.congr
    intro n
    exact signedVM_eq _ _ _ _
  have hw := hp.add hs'
  simp only [add_zero] at hw
  have hd : Tendsto (fun n => parityWindow n (L n) (R n)- weightedWindow n (L n) (R n) (targetWeight n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (upper_boundary_vanishes L R hR hB)
    filter_upwards [hP] with n p
    rw [Real.norm_eq_abs]
    apply window_error
    intro d hd
    have hsq := Nat.pow_le_pow_left (show L n+1≤d by omega) 2
    exact p.trans_le (hsq.trans (Nat.pow_le_pow_right (by omega) (by norm_num : 2≤3)))
  have hz := hd.add hw
  simpa using hz

#print axioms upper_boundary_vanishes
#print axioms upper_parity_from_modes
end
end AsalSecim.HalfApprox
