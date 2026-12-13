module

public import StoppingPrime.MainTheorem

@[expose] public section
open Filter Finset
open scoped Topology

namespace AsalSecim.Gn3
open HalfApprox PrimeSums ArithmeticFunction SquareBoundary Bands

/-- Centered two-floor parity window. -/
noncomputable def pw2 (n L R : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (R-L), centeredPrime (fun p => oddBoxes n p) (L+i+1) * logPrimeWeight (L+i+1)

theorem signed_error2 {n p : ℕ} (m : ℕ) (hp : p.Prime) :
    |centeredPrime (fun q => oddBoxes n q) p - signedApprox m n p| ≤
      envelope m (xPhase n p) := by
  classical
  have h := half_error m (xPhase n p)
  have he := odd_boxes_sander_iff n p hp.pos
  change oddBoxes n p ↔
    (¬ Int.fract (xPhase n p) < 1/2) ∧ Int.fract (yPhase n p) < 1/2 ∨
      Int.fract (xPhase n p) < 1/2 ∧ ¬ Int.fract (yPhase n p) < 1/2 at he
  by_cases hx : Int.fract (xPhase n p) < 1/2 <;> by_cases hy : Int.fract (yPhase n p) < 1/2
  all_goals
    simp only [centeredPrime, hp, he, signedApprox, bit, hx, hy, not_true_eq_false,
      not_false_eq_true, and_true, and_false,
      or_true, or_false, ite_true, ite_false] at h ⊢
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1,h.2]

theorem window_error2 (m n L R : ℕ) :
    |pw2 n L R - weightedWindow n L R (signedApprox m n)| ≤
      weightedWindow n L R (fun p => envelope m (xPhase n p)) := by
  classical
  unfold pw2 weightedWindow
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
    exact mul_le_mul_of_nonneg_right (signed_error2 m hp) hw
  · simp [centeredPrime, hp]

theorem rpow_dominate (c α β : ℝ) (h : α < β) :
    ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^α ≤ (n:ℝ)^β := by
  have H := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [H.eventually (eventually_ge_atTop c), eventually_ge_atTop 1] with n hc hn
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hsplit : (n:ℝ)^β = (n:ℝ)^(β-α) * (n:ℝ)^α := by
    rw [← Real.rpow_add hx]; ring_nf
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx.le _)

theorem boundary_vanishes2 (σ : ℝ) (hσ : 0 < σ) (L R : ℕ → ℕ)
    (hL : ∀ᶠ n : ℕ in atTop, σ * scale n ≤ L n) (hRn : ∀ᶠ n in atTop, R n ≤ n) :
    Tendsto (fun n => weightedWindow n (L n) (R n)
      (fun p => envelope (smoothingOrder n^2) (xPhase n p))) atTop (𝓝 0) := by
  have hnlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => Real.log n / scale n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp hnlim
  have ha' : Tendsto (fun n : ℕ => σ⁻¹ * (Real.log n / scale n)) atTop (𝓝 0) := by
    simpa using ha.const_mul σ⁻¹
  have h2 : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)) atTop atTop := by
    simpa using hnlim.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hlog : Tendsto logSize atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h2)
  have hz := ha'.add (tendsto_inv_atTop_zero.comp hlog)
  apply squeeze_zero' _ _ (by simpa using hz)
  · filter_upwards with n
    unfold weightedWindow
    apply sum_nonneg
    intro i _
    split
    · unfold envelope logPrimeWeight; positivity
    · exact le_rfl
  · filter_upwards [hL, hRn, eventually_ge_atTop (1:ℕ)] with n hLn hg hn
    apply (window_boundary n _ _ _ (by omega) hg (Nat.zero_lt_succ _)).trans
    apply add_le_add
    · have hsc : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
      have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg _
      have hden : σ * scale n ≤ ((L n + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc Real.log n / ((L n + 1 : ℕ) : ℝ) ≤ Real.log n / (σ * scale n) :=
            div_le_div_of_nonneg_left hlogn (by positivity) hden
        _ = σ⁻¹ * (Real.log n / scale n) := by field_simp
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


theorem series_vanishes2 (τ : ℝ) (L R : ℕ → ℕ)
    (hL4 : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ) ≤ L n)
    (hR : ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ τ * scale n) :
    Tendsto (fun n => seriesWindow vonMangoldt (L n) (R n) (targetWeight n)) atTop (𝓝 0) := by
  have hR38 : ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ (n:ℝ)^(3/8:ℝ) := by
    filter_upwards [hR, rpow_dominate τ (1/3) (3/8) (by norm_num)] with n h1 h2
    exact h1.trans h2
  have hR91 : ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ (n:ℝ)^(91/100:ℝ) := by
    filter_upwards [hR38, eventually_ge_atTop 1] with n h hn
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  have hRn : ∀ᶠ n in atTop, R n ≤ n := by
    filter_upwards [hR38, eventually_ge_atTop 1] with n h hn
    have h1 : (n:ℝ)^(3/8:ℝ) ≤ (n:ℝ)^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    rw [Real.rpow_one] at h1
    exact_mod_cast h.trans h1
  obtain ⟨η,hη,hfreq⟩ := first_frequency_subwindows L R hL4 hR91
  let δ := min (η/4) (1/8)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ8 : δ ≤ 1/8 := min_le_right ..
  have hδ' : δ≤1/4 := hδ8.trans (by norm_num)
  have hgap : 2*δ<η := by have hh : δ≤η/4 := min_le_left ..; linarith
  obtain ⟨c,hc,hboundary⟩ := envelope_total_window δ hδ hδ'
  apply squeeze_zero_norm' _ (three_errors_vanish R hRn η δ c hη hgap hc)
  filter_upwards [hL4,hfreq,hboundary,hRn,smooth_degree_supported,eventually_ge_atTop 1,hR38]
    with n hLo hf hb hRn hsupp hn hR38n
  let m := smoothingOrder n^2
  let W := Wt n
  let E := modeError R η n
  let D := 4*(m:ℝ)+1
  let C := 1+(Real.log 2)⁻¹
  have hC : 0≤ C := by dsimp [C]; positivity
  have hx : 0<(n:ℝ) := by exact_mod_cast hn
  have hD : D≤37*W^6 := (smooth_degree_bounds n hn).2.2.2.1
  have hW : 1≤ W := (smooth_degree_bounds n hn).1
  have hWpos := zero_lt_one.trans_le hW
  have hd0 : 0≤ D := by dsimp [D]; positivity
  have hE : 0≤ E := by
    dsimp [E,modeError]; change 0≤30*((dyadic (R n):ℝ)+1)^2*W*(n:ℝ)^(-η); positivity
  have fbound (u v : ℕ) (hu : L n≤ u) (hv : v≤ R n) (k l : ℤ)
      (hk : k∈(indices (2*m)).erase 0) (hl : |(l:ℝ)|≤(n:ℝ)^(1/100:ℝ)) :
      ‖freqWindow vonMangoldt u v (-(n:ℝ)/2*k) (-(n:ℝ)/2*l)‖≤ E := by
    obtain ⟨h₁,h₂⟩ := frequency_member m k hk
    have hh := hf u v hu hv (-k) (-l) (neg_ne_zero.mpr h₁) (by simpa using h₂.trans hsupp) (by simpa using hl)
    change ‖freqWindow vonMangoldt u v ((n:ℝ)/2*((-k:ℤ):ℝ)) ((n:ℝ)/2*((-l:ℤ):ℝ))‖≤ E at hh
    simpa only [Int.cast_neg,mul_neg,neg_div,neg_mul] using hh
  have hdouble := double_smooth_expansion m m n (L n) (R n) E hE
    (fun k hk l hl => fbound _ _ le_rfl le_rfl k l hk ((frequency_member m l hl).2.trans hsupp))
  have hRpow : (R n:ℝ) ≤ (n:ℝ)^(1/2-δ) :=
    hR38n.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))
  have hcen := (smooth_degree_bounds n hn).2.2.2.2
  have hb' := hb (L n) (R n) m hLo hRpow hRn
    (by apply le_trans _ hsupp; change (m:ℝ)≤2*(m:ℝ); linarith [(Nat.cast_nonneg m : (0:ℝ)≤ m)])
  have hbd : |signedVM m n (L n) (R n)-doubleSmooth m m n (L n) (R n)| ≤ C*(1/W+10*(W^2*(n:ℝ)^(-c))) := by
    apply (low_double_error ..).trans (hb'.trans _)
    have hdy := dyadic_size (R n) n hRn hn
    have hlog : Real.log (2*(n:ℝ))≤ W := by dsimp [W,Wt]; linarith
    have hn1 : (1:ℝ)≤ n := by exact_mod_cast hn
    have hlog0 : 0≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
    change (dyadic (R n):ℝ)+1≤ C*W at hdy
    change 1/Real.sqrt ((m:ℝ)+1)≤1/W^3 at hcen
    calc
      _ ≤ (C*W)*W*(1/W^3+10*(n:ℝ)^(-c)) := by gcongr
      _ = _ := by field_simp [hWpos.ne'] <;> ring
  have hd' : |doubleSmooth m m n (L n) (R n)|≤2738*W^12*E := by
    apply hdouble.trans
    change 2*D*D*E≤_
    have hh := pow_le_pow_left₀ hd0 hD 2
    apply mul_le_mul_of_nonneg_right _ hE
    nlinarith only [hh]
  have hmid : 0 ≤ 37*W^6*(E+(n:ℝ)^(2*δ)*E) := by positivity
  rw [Real.norm_eq_abs]
  change |seriesWindow vonMangoldt (L n) (R n) (signedApprox m n)|≤_
  rw [←signedVM_eq]
  have hh := abs_add_le (signedVM m n (L n) (R n)-doubleSmooth m m n (L n) (R n)) (doubleSmooth m m n (L n) (R n))
  rw [sub_add_cancel] at hh
  change _≤2738*W^12*E+37*W^6*(E+(n:ℝ)^(2*δ)*E)+C*(1/W+10*(W^2*(n:ℝ)^(-c)))
  linarith only [hh,hd',hbd,hmid]

/-- Step A': the centered two-floor parity window vanishes at the cube-root scale. -/
theorem pw2_tendsto (σ τ : ℝ) (hσ : 0 < σ) (L R : ℕ → ℕ)
    (hL : ∀ᶠ n : ℕ in atTop, σ * scale n ≤ L n)
    (hR : ∀ᶠ n : ℕ in atTop, (R n:ℝ) ≤ τ * scale n) :
    Tendsto (fun n => pw2 n (L n) (R n)) atTop (𝓝 0) := by
  have hL4 : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ) ≤ L n := by
    filter_upwards [hL, rpow_dominate (4/σ) (1/4) (1/3) (by norm_num)] with n h1 h2
    have : 4*(n:ℝ)^(1/4:ℝ) ≤ σ * scale n := by
      have := mul_le_mul_of_nonneg_left h2 hσ.le
      unfold scale
      calc 4*(n:ℝ)^(1/4:ℝ) = σ * (4/σ * (n:ℝ)^(1/4:ℝ)) := by field_simp
        _ ≤ _ := this
    linarith
  have hRn : ∀ᶠ n in atTop, R n ≤ n := by
    filter_upwards [hR, rpow_dominate τ (1/3) 1 (by norm_num)] with n h1 h2
    rw [Real.rpow_one] at h2
    exact_mod_cast h1.trans h2
  have hscale : Tendsto (fun n : ℕ => σ * scale n) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)).const_mul_atTop hσ
  have hLlim : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' atTop hL hscale)
  have hser := series_vanishes2 τ L R hL4 hR
  have htail := prime_to_vonMangoldt L R targetWeight hLlim
    (fun n d => (signed_bound _ n d).trans (by norm_num))
  have hbdry := boundary_vanishes2 σ hσ L R hL hRn
  have hsum := (htail.add hser)
  simp only [sub_add_cancel, add_zero] at hsum
  have hfin : Tendsto (fun n => pw2 n (L n) (R n) -
      weightedWindow n (L n) (R n) (targetWeight n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hbdry
    intro n
    rw [Real.norm_eq_abs]
    exact window_error2 _ n _ _
  have := hfin.add hsum
  simpa using this


/-- Step U: uniform smallness over all sub-windows. -/
theorem pw2_uniform (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 ≤ τ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L R : ℕ, σ * scale n ≤ L → (R:ℝ) ≤ τ * scale n → |pw2 n L R| ≤ ε := by
  classical
  by_contra h
  rw [not_eventually] at h
  let P : ℕ → Prop := fun n => ∃ L R : ℕ, σ * scale n ≤ L ∧ (R:ℝ) ≤ τ * scale n ∧ ε < |pw2 n L R|
  let Lf : ℕ → ℕ := fun n => if hP : P n then hP.choose else ⌈σ * scale n⌉₊
  let Rf : ℕ → ℕ := fun n => if hP : P n then hP.choose_spec.choose else 0
  have hLf : ∀ n, σ * scale n ≤ Lf n := by
    intro n
    by_cases hP : P n
    · simp only [Lf, hP, dite_true]; exact hP.choose_spec.choose_spec.1
    · simp only [Lf, hP, dite_false]; exact Nat.le_ceil _
  have hRf : ∀ n, (Rf n : ℝ) ≤ τ * scale n := by
    intro n
    by_cases hP : P n
    · simp only [Rf, hP, dite_true]; exact hP.choose_spec.choose_spec.2.1
    · simp only [Rf, hP, dite_false, Nat.cast_zero]
      exact mul_nonneg hτ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hlim := pw2_tendsto σ τ hσ Lf Rf (Eventually.of_forall hLf) (Eventually.of_forall hRf)
  have hev : ∀ᶠ n in atTop, |pw2 n (Lf n) (Rf n)| < ε := by
    have := Metric.tendsto_nhds.mp hlim ε hε
    simpa [Real.dist_eq] using this
  obtain ⟨n, hbad, hgood⟩ := (h.and_eventually hev).exists
  have hP : P n := by
    by_contra hnP
    apply hbad
    intro L R h1 h2
    by_contra h3
    exact hnP ⟨L, R, h1, h2, lt_of_not_ge h3⟩
  have hspec := hP.choose_spec.choose_spec.2.2
  have e1 : Lf n = hP.choose := by simp only [Lf, hP, dite_true]
  have e2 : Rf n = hP.choose_spec.choose := by simp only [Rf, hP, dite_true]
  rw [e1, e2] at hgood
  exact absurd hspec (not_lt.mpr hgood.le)

theorem exponent_above_fourth {n p : ℕ} (hp : p.Prime) (h : n < p^4) :
    exponent n p = n / p + n / p^2 + n / p^3 := by
  unfold exponent
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : (4:ℕ) ≠ 0) h)]
  rw [show Finset.Ico 1 4 = ({1,2,3} : Finset ℕ) by decide +kernel]
  simp [add_assoc]

theorem two_floor_boxes (n p : ℕ) (hp : 0 < p) : (n / p + n / p^2) % 2 = 1 ↔ oddBoxes n p := by
  have h₁ := parity_box n p hp
  have h₂ := parity_box n (p^2) (pow_pos hp 2)
  rw [Nat.add_mod]
  unfold oddBoxes
  have ha := Nat.mod_lt (n/p) (by decide : 0 < 2)
  have hb := Nat.mod_lt (n/p^2) (by decide : 0 < 2)
  omega

noncomputable def sgn (j : ℕ) : ℝ := if j % 2 = 0 then 1 else -1

theorem centered_sign {n d : ℕ} (h4 : d.Prime → n < d^4) :
    centeredPrime (fun p => exponent n p % 2 = 1) d =
      sgn (n / d^3) * centeredPrime (fun p => oddBoxes n p) d := by
  classical
  by_cases hd : d.Prime
  · have he := exponent_above_fourth hd (h4 hd)
    have hb := two_floor_boxes n d hd.pos
    have hm1 := Nat.mod_lt (n/d + n/d^2) (by decide : 0 < 2)
    have hm2 := Nat.mod_lt (n/d^3) (by decide : 0 < 2)
    by_cases hj : (n / d^3) % 2 = 0 <;> by_cases hbox : oddBoxes n d
    · have hE : exponent n d % 2 = 1 := by rw [he]; have := hb.mpr hbox; omega
      simp [centeredPrime, hd, sgn, hj, hbox, hE]
    · have hE : ¬ exponent n d % 2 = 1 := by rw [he]; have := mt hb.mp hbox; omega
      simp [centeredPrime, hd, sgn, hj, hbox, hE]
    · have hE : ¬ exponent n d % 2 = 1 := by rw [he]; have := hb.mpr hbox; omega
      simp [centeredPrime, hd, sgn, hj, hbox, hE]; norm_num
    · have hE : exponent n d % 2 = 1 := by rw [he]; have := mt hb.mp hbox; omega
      simp [centeredPrime, hd, sgn, hj, hbox, hE]; norm_num
  · simp [centeredPrime, hd]


def V (n j : ℕ) : ℕ := Nat.findGreatest (fun d => j * d^3 ≤ n) n

theorem V_iff {n j d : ℕ} (hj : 0 < j) : d ≤ V n j ↔ j * d^3 ≤ n := by
  constructor
  · intro h
    have hspec : j * (V n j)^3 ≤ n :=
      Nat.findGreatest_spec (P := fun d => j * d^3 ≤ n) (m := 0) (Nat.zero_le n) (by simp)
    exact le_trans (Nat.mul_le_mul_left j (Nat.pow_le_pow_left h 3)) hspec
  · intro h
    have hdn : d ≤ n := by
      by_cases hd : d = 0
      · omega
      · calc d ≤ d^3 := Nat.le_self_pow (by norm_num) d
          _ ≤ j * d^3 := Nat.le_mul_of_pos_left _ hj
          _ ≤ n := h
    exact Nat.le_findGreatest (P := fun d => j * d^3 ≤ n) hdn h

theorem fiber_eq (n L R j : ℕ) :
    (Finset.Ico (L+1) (R+1)).filter (fun d => n / d^3 = j) =
      Finset.Ico (max L (V n (j+1)) + 1) ((if j = 0 then R else min R (V n j)) + 1) := by
  ext d
  simp only [mem_filter, mem_Ico]
  have hV1 : d ≤ V n (j+1) ↔ (j+1) * d^3 ≤ n := V_iff (by omega)
  by_cases hd : d = 0
  · subst hd; constructor <;> intro h <;> omega
  have hd3 : 0 < d^3 := pow_pos (Nat.pos_of_ne_zero hd) 3
  have hdiv : n / d^3 = j ↔ j * d^3 ≤ n ∧ ¬ (j+1) * d^3 ≤ n := by
    rw [← Nat.le_div_iff_mul_le hd3, ← Nat.le_div_iff_mul_le hd3]; omega
  by_cases hj : j = 0
  · subst hj
    simp only [ite_true]
    rw [hdiv]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩
      have : ¬ d ≤ V n (0+1) := fun hh => h4 (hV1.mp hh)
      omega
    · rintro ⟨h1, h2⟩
      have : ¬ d ≤ V n (0+1) := by omega
      exact ⟨by omega, by omega, fun hh => this (hV1.mpr hh)⟩
  · simp only [hj, ite_false]
    have hV0 : d ≤ V n j ↔ j * d^3 ≤ n := V_iff (by omega)
    rw [hdiv]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have a1 : ¬ d ≤ V n (j+1) := fun hh => h4 (hV1.mp hh)
      have a2 : d ≤ V n j := hV0.mpr h3
      omega
    · rintro ⟨h1, h2⟩
      have a1 : ¬ d ≤ V n (j+1) := by omega
      have a2 : d ≤ V n j := by omega
      exact ⟨by omega, hV0.mp a2, fun hh => a1 (hV1.mpr hh)⟩

theorem win_eq (f : ℕ → ℝ) (L R : ℕ) :
    ∑ i ∈ Finset.range (R-L), f (L+i+1) = ∑ d ∈ Finset.Ico (L+1) (R+1), f d := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  apply Finset.sum_congr rfl
  intro i _
  congr 1; omega

theorem pwe_fibers (n L R J : ℕ) (hJ : ∀ d ∈ Finset.Ico (L+1) (R+1), n / d^3 ≤ J)
    (h4 : ∀ d ∈ Finset.Ico (L+1) (R+1), d.Prime → n < d^4) :
    parityWindow n L R = ∑ j ∈ Finset.range (J+1),
      sgn j * pw2 n (max L (V n (j+1))) (if j = 0 then R else min R (V n j)) := by
  unfold parityWindow
  rw [win_eq (fun d => centeredPrime (fun p => exponent n p % 2 = 1) d * logPrimeWeight d)]
  have hmaps : ∀ d ∈ Finset.Ico (L+1) (R+1), n / d^3 ∈ Finset.range (J+1) := by
    intro d hd; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ d hd))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro j _
  unfold pw2
  rw [win_eq (fun d => centeredPrime (fun p => oddBoxes n p) d * logPrimeWeight d), ← fiber_eq,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  rw [centered_sign (h4 d hd'.1), hd'.2]
  ring

theorem pwe_uniform (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L R : ℕ, a * scale n ≤ L → (R:ℝ) ≤ t * scale n →
      |parityWindow n L R| ≤ ε := by
  let J := ⌈(a⁻¹)^3⌉₊
  have hJ1 : (0:ℝ) < (J:ℝ) + 1 := by positivity
  have hscale : Tendsto (fun n : ℕ => scale n) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [pw2_uniform a t ha ht (ε/((J:ℝ)+1)) (div_pos hε hJ1),
    hscale.eventually (eventually_ge_atTop ((a⁻¹)^4)), eventually_gt_atTop 0]
    with n hU hbig hn L R hL hR
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < scale n := Real.rpow_pos_of_pos hnR _
  have hcube : (scale n)^3 = n := by
    unfold scale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  have hdbig : ∀ d ∈ Finset.Ico (L+1) (R+1), a * scale n < d := by
    intro d hd
    have : L < d := by have := (Finset.mem_Ico.mp hd).1; omega
    exact lt_of_le_of_lt hL (by exact_mod_cast this)
  have hJb : ∀ d ∈ Finset.Ico (L+1) (R+1), n / d^3 ≤ J := by
    intro d hd
    have hda := hdbig d hd
    have hdpos : (0:ℝ) < d := lt_trans (by positivity) hda
    have h3 : a^3 * n < (d:ℝ)^3 := by
      rw [← hcube, ← mul_pow]; exact pow_lt_pow_left₀ hda (by positivity) (by norm_num)
    have hdiv : ((n / d^3 : ℕ) : ℝ) ≤ (n:ℝ) / (d:ℝ)^3 := by
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := d^3)
      simpa using this
    have hlt : (n:ℝ) / (d:ℝ)^3 < (a⁻¹)^3 := by
      rw [div_lt_iff₀ (by positivity), inv_pow]
      rw [inv_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
    have : ((n / d^3 : ℕ) : ℝ) ≤ J := (hdiv.trans hlt.le).trans (Nat.le_ceil _)
    exact_mod_cast this
  have h4 : ∀ d ∈ Finset.Ico (L+1) (R+1), d.Prime → n < d^4 := by
    intro d hd _
    have hda := hdbig d hd
    have h1 : (a * scale n)^4 < (d:ℝ)^4 := pow_lt_pow_left₀ hda (by positivity) (by norm_num)
    have h2 : (n:ℝ) ≤ (a * scale n)^4 := by
      have e : (a * scale n)^4 = (a^4 * scale n) * (scale n)^3 := by ring
      rw [e, hcube]
      have : 1 ≤ a^4 * scale n := by
        have := mul_le_mul_of_nonneg_left hbig (by positivity : (0:ℝ) ≤ a^4)
        rwa [inv_pow, mul_inv_cancel₀ (by positivity)] at this
      nlinarith
    exact_mod_cast lt_of_le_of_lt h2 h1
  rw [pwe_fibers n L R J hJb h4]
  calc |∑ j ∈ Finset.range (J+1), sgn j * pw2 n (max L (V n (j+1))) (if j = 0 then R else min R (V n j))|
      ≤ ∑ j ∈ Finset.range (J+1), ε/((J:ℝ)+1) := by
        apply (Finset.abs_sum_le_sum_abs ..).trans
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have hsg : |sgn j| = 1 := by unfold sgn; split <;> simp
        rw [hsg, one_mul]
        apply hU
        · exact hL.trans (by exact_mod_cast le_max_left L _)
        · refine le_trans ?_ hR
          split
          · exact le_rfl
          · exact_mod_cast min_le_left R _
    _ = ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp


theorem abel (a : ℕ → ℝ) (L m : ℕ) :
    ∑ i ∈ Finset.range m, a (L+i+1) * ((L+i+1 : ℕ) : ℝ) =
      ((L+m : ℕ):ℝ) * ∑ i ∈ Finset.range m, a (L+i+1) -
        ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range k, a (L+i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => a (L+i+1)),
      Finset.sum_range_succ (fun k => ∑ i ∈ Finset.range k, a (L+i+1))]
    push_cast; ring

noncomputable def oddMass (n L R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico (L+1) (R+1), if d.Prime ∧ exponent n d % 2 = 1 then Real.log d else 0

noncomputable def primeMass (L R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico (L+1) (R+1), if d.Prime then Real.log d else 0

theorem mass_identity (n L R : ℕ) :
    oddMass n L R - primeMass L R / 2 =
      ∑ i ∈ Finset.range (R-L), (centeredPrime (fun p => exponent n p % 2 = 1) (L+i+1) *
        logPrimeWeight (L+i+1)) * ((L+i+1 : ℕ) : ℝ) := by
  classical
  rw [win_eq (fun d => centeredPrime (fun p => exponent n p % 2 = 1) d * logPrimeWeight d * ((d:ℕ):ℝ))]
  unfold oddMass primeMass
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
  have hdR : (d:ℝ) ≠ 0 := by positivity
  unfold centeredPrime logPrimeWeight
  by_cases hp : d.Prime <;> by_cases ho : exponent n d % 2 = 1
  all_goals simp only [hp, ho, and_self, and_true, and_false, true_and, false_and, ite_true, ite_false]
  all_goals field_simp
  all_goals ring

theorem abel_bound (ε : ℝ) (n L R : ℕ) (hLR : L ≤ R)
    (hpw : ∀ k, L ≤ k → k ≤ R → |parityWindow n L k| ≤ ε) :
    |oddMass n L R - primeMass L R / 2| ≤ 2 * R * ε := by
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hpw L le_rfl hLR)
  rw [mass_identity, abel (fun d => centeredPrime (fun p => exponent n p % 2 = 1) d * logPrimeWeight d) L (R-L)]
  have hS : ∀ k, k ≤ R - L → |∑ i ∈ Finset.range k,
      centeredPrime (fun p => exponent n p % 2 = 1) (L+i+1) * logPrimeWeight (L+i+1)| ≤ ε := by
    intro k hk
    have := hpw (L+k) (by omega) (by omega)
    unfold parityWindow at this
    rwa [Nat.add_sub_cancel_left] at this
  have hLm : L + (R - L) = R := by omega
  rw [hLm]
  have h1 : |(R:ℝ) * ∑ i ∈ Finset.range (R-L),
      centeredPrime (fun p => exponent n p % 2 = 1) (L+i+1) * logPrimeWeight (L+i+1)| ≤ R * ε := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg R)]
    exact mul_le_mul_of_nonneg_left (hS _ le_rfl) (Nat.cast_nonneg R)
  have h2 : |∑ k ∈ Finset.range (R-L), ∑ i ∈ Finset.range k,
      centeredPrime (fun p => exponent n p % 2 = 1) (L+i+1) * logPrimeWeight (L+i+1)| ≤ R * ε := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ k ∈ Finset.range (R-L), ε :=
          Finset.sum_le_sum (fun k hk => hS k (Finset.mem_range.mp hk).le)
      _ = ((R - L : ℕ) : ℝ) * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ R * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le R L) hε
  have := abs_sub (R * ∑ i ∈ Finset.range (R-L),
      centeredPrime (fun p => exponent n p % 2 = 1) (L+i+1) * logPrimeWeight (L+i+1))
    (∑ k ∈ Finset.range (R-L), ∑ i ∈ Finset.range k,
      centeredPrime (fun p => exponent n p % 2 = 1) (L+i+1) * logPrimeWeight (L+i+1))
  linarith

theorem theta_nat (N : ℕ) :
    Chebyshev.theta N = ∑ d ∈ Finset.Ico 1 (N+1), if d.Prime then Real.log d else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega

theorem primeMass_eq (L R : ℕ) (h : L ≤ R) :
    primeMass L R = Chebyshev.theta R - Chebyshev.theta L := by
  rw [theta_nat, theta_nat]
  unfold primeMass
  rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ L+1) (by omega : L+1 ≤ R+1)]
  ring

theorem logG_eq (n b : ℕ) :
    Real.log (prefixG n b) = ∑ d ∈ Finset.Ico 1 (b+1), if d ∈ candidates n then Real.log d else 0 := by
  unfold prefixG
  rw [Nat.cast_prod, Real.log_prod]
  · rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      have := (Finset.mem_filter.mp h1).2.1.pos
      exact ⟨⟨by omega, by omega⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, by omega⟩
  · intro d hd
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.1.pos
    positivity

theorem logG_split (n L R : ℕ) (hLR : L ≤ R) (hRn : R ≤ n)
    (hwin : ∀ d ∈ Finset.Ico (L+1) (R+1), d.Prime → n < d^4 ∧ 2 * d ≤ n) :
    oddMass n L R ≤ Real.log (prefixG n R) ∧
      Real.log (prefixG n R) ≤ Chebyshev.theta L + oddMass n L R := by
  rw [logG_eq, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ L+1) (by omega : L+1 ≤ R+1)]
  have hhigh : ∑ d ∈ Finset.Ico (L+1) (R+1), (if d ∈ candidates n then Real.log d else 0) =
      oddMass n L R := by
    unfold oddMass
    apply Finset.sum_congr rfl
    intro d hd
    have hdR := (Finset.mem_Ico.mp hd).2
    by_cases hp : d.Prime
    · obtain ⟨h4, h2⟩ := hwin d hd hp
      have he := exponent_above_fourth hp h4
      have hq : 2 ≤ n / d := (Nat.le_div_iff_mul_le hp.pos).mpr h2
      have hiff : d ∈ candidates n ↔ (d.Prime ∧ exponent n d % 2 = 1) := by
        simp only [candidates, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, h1, h2', _⟩; exact ⟨h1, h2'⟩
        · rintro ⟨h1, h2'⟩
          have hA : 3 ≤ exponent n d := by
            have z1 := Nat.zero_le (n / d^2)
            have z2 := Nat.zero_le (n / d^3)
            rw [he] at h2' ⊢
            omega
          exact ⟨by omega, h1, h2', hA⟩
      simp only [hiff]
    · have : d ∉ candidates n := by
        simp only [candidates, Finset.mem_filter]; intro h; exact hp h.2.1
      simp [this, hp]
  rw [hhigh]
  have hlow0 : 0 ≤ ∑ d ∈ Finset.Ico 1 (L+1), (if d ∈ candidates n then Real.log d else 0) := by
    apply Finset.sum_nonneg
    intro d hd
    split
    · exact Real.log_natCast_nonneg d
    · exact le_rfl
  have hlow1 : ∑ d ∈ Finset.Ico 1 (L+1), (if d ∈ candidates n then Real.log d else 0) ≤
      Chebyshev.theta L := by
    rw [theta_nat]
    apply Finset.sum_le_sum
    intro d hd
    by_cases hc : d ∈ candidates n
    · have hp : d.Prime := (Finset.mem_filter.mp hc).2.1
      simp [hc, hp]
    · simp only [hc, ite_false]
      split
      · exact Real.log_natCast_nonneg d
      · exact le_rfl
  constructor <;> linarith


theorem scale_tendsto : Tendsto (fun n : ℕ => scale n) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)

theorem theta_ratio : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC, hθ⟩ := UpperPhase.upper_theta_any_power 1
  have hz : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds Real.tendsto_log_atTop
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ hz
  filter_upwards [hθ, eventually_gt_atTop (1:ℝ)] with x hx h1
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs]
  have e : Chebyshev.theta x / x - 1 = (Chebyshev.theta x - x) / x := by field_simp
  rw [e, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
  calc |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ 1 := hx
    _ = C / Real.log x * x := by rw [pow_one]; ring

theorem theta_scale (c : ℝ) (hc : 0 < c) (N : ℕ → ℕ)
    (hN : ∀ᶠ n in atTop, |(N n : ℝ) - c * scale n| ≤ 1) :
    Tendsto (fun n => Chebyshev.theta (N n) / scale n) atTop (𝓝 c) := by
  have hlow : Tendsto (fun n : ℕ => c * scale n - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (scale_tendsto.const_mul_atTop hc)
  have hNlim : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hlow
    filter_upwards [hN] with n h
    have := (abs_le.mp h).1
    change c * scale n - 1 ≤ (N n : ℝ)
    linarith
  have h1 := theta_ratio.comp hNlim
  have hinv : Tendsto (fun n : ℕ => (scale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp scale_tendsto
  have hratio : Tendsto (fun n => (N n : ℝ) / scale n) atTop (𝓝 c) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' _ hinv
    filter_upwards [hN, scale_tendsto.eventually (eventually_gt_atTop 0)] with n h hs
    rw [Real.norm_eq_abs]
    have e : (N n : ℝ) / scale n - c = ((N n : ℝ) - c * scale n) / scale n := by field_simp
    rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs, inv_mul_cancel₀ hs.ne']
    exact h
  have hprod := h1.mul hratio
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [hNlim.eventually (eventually_gt_atTop 0)] with n hn
  change Chebyshev.theta (N n) / (N n : ℝ) * ((N n : ℝ) / scale n) = _
  field_simp

/-- Uniform Abel estimate in units of `scale n`. -/
theorem mass_uniform (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L R : ℕ, a * scale n ≤ L → L ≤ R → (R:ℝ) ≤ t * scale n →
      |oddMass n L R - primeMass L R / 2| ≤ ε * scale n := by
  have hε' : 0 < ε / (2 * t + 1) := div_pos hε (by positivity)
  filter_upwards [pwe_uniform a t ha ht _ hε', eventually_gt_atTop 0] with n hU hn L R hL hLR hR
  have hs : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hb := abel_bound (ε / (2 * t + 1)) n L R hLR (fun k hk1 hk2 => hU L k hL
    (le_trans (by exact_mod_cast hk2) hR))
  apply hb.trans
  have h1 : 2 * (R:ℝ) * (ε / (2 * t + 1)) ≤ 2 * (t * scale n) * (ε / (2 * t + 1)) := by
    apply mul_le_mul_of_nonneg_right _ hε'.le
    linarith
  apply h1.trans
  have e : 2 * (t * scale n) * (ε / (2 * t + 1)) = ε * scale n * (2 * t / (2 * t + 1)) := by
    field_simp
  rw [e]
  have hfrac : 2 * t / (2 * t + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  exact mul_le_of_le_one_right (by positivity) hfrac

/-- Theorem 3, density step: candidates have logarithmic density 1/2 at the cube-root scale. -/
theorem density : DensityAtCubeScale := by
  intro t ht
  -- for each a in (0,t) and ε>0 a two-sided eventual bound
  have key : ∀ a : ℝ, 0 < a → a < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (t - a) / 2 - ε < Real.log (prefixG n ⌊t * scale n⌋₊ : ℝ) / scale n ∧
      Real.log (prefixG n ⌊t * scale n⌋₊ : ℝ) / scale n < (t + a) / 2 + ε := by
    intro a ha hat ε hε
    let Lf : ℕ → ℕ := fun n => ⌈a * scale n⌉₊
    let Rf : ℕ → ℕ := fun n => ⌊t * scale n⌋₊
    have hLθ := theta_scale a ha Lf (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hs : 0 ≤ a * scale n := mul_nonneg ha.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have h1 := Nat.le_ceil (a * scale n)
      have h2 := Nat.ceil_lt_add_one hs
      rw [abs_le]; constructor <;> linarith)
    have hRθ := theta_scale t ht Rf (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hs : 0 ≤ t * scale n := mul_nonneg ht.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have h1 := Nat.floor_le hs
      have h2 := Nat.lt_floor_add_one (t * scale n)
      rw [abs_le]; constructor <;> linarith)
    have hLθ1 := (tendsto_order.mp hLθ).1 (a - ε/2) (by linarith)
    have hLθ2 := (tendsto_order.mp hLθ).2 (a + ε/2) (by linarith)
    have hRθ1 := (tendsto_order.mp hRθ).1 (t - ε/2) (by linarith)
    have hRθ2 := (tendsto_order.mp hRθ).2 (t + ε/2) (by linarith)
    have hbig1 := scale_tendsto.eventually (eventually_ge_atTop (2 / (t - a)))
    have hbig2 := scale_tendsto.eventually (eventually_ge_atTop ((a⁻¹)^4))
    have hdom := rpow_dominate (2 * t) (1/3) 1 (by norm_num)
    filter_upwards [mass_uniform a t ha ht.le (ε/2) (by positivity), hLθ1, hLθ2, hRθ1, hRθ2,
      hbig1, hbig2, hdom, eventually_gt_atTop 0] with n hM h1 h2 h3 h4 hb1 hb2 hdom hn
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < scale n := Real.rpow_pos_of_pos hnR _
    have hcube : (scale n)^3 = n := by
      unfold scale
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
    have hLa : a * scale n ≤ (Lf n : ℝ) := Nat.le_ceil _
    have hRt : (Rf n : ℝ) ≤ t * scale n := Nat.floor_le (by positivity)
    have hLR : Lf n ≤ Rf n := by
      have hgap : a * scale n + 1 ≤ t * scale n := by
        have := mul_le_mul_of_nonneg_left hb1 (sub_pos.mpr hat).le
        rw [mul_div_cancel₀ _ (sub_pos.mpr hat).ne'] at this
        linarith
      have h5 : (Lf n : ℝ) < a * scale n + 1 := Nat.ceil_lt_add_one (by positivity)
      have h6 : t * scale n < (Rf n : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (Lf n : ℝ) < (Rf n : ℝ) + 1 := by linarith
      have : Lf n < Rf n + 1 := by exact_mod_cast this
      omega
    have h2t : 2 * t * scale n ≤ n := by
      rw [Real.rpow_one] at hdom; unfold scale; exact hdom
    have hRn : Rf n ≤ n := by
      have : (Rf n : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hwin : ∀ d ∈ Finset.Ico (Lf n + 1) (Rf n + 1), d.Prime → n < d^4 ∧ 2 * d ≤ n := by
      intro d hd _
      have hd' := Finset.mem_Ico.mp hd
      have hda : a * scale n < d := lt_of_le_of_lt hLa (by exact_mod_cast (by omega : Lf n < d))
      have hdt : (d:ℝ) ≤ t * scale n := le_trans (by exact_mod_cast (by omega : d ≤ Rf n)) hRt
      constructor
      · have h1' : (a * scale n)^4 < (d:ℝ)^4 := pow_lt_pow_left₀ hda (by positivity) (by norm_num)
        have h2' : (n:ℝ) ≤ (a * scale n)^4 := by
          have e : (a * scale n)^4 = (a^4 * scale n) * (scale n)^3 := by ring
          rw [e, hcube]
          have : 1 ≤ a^4 * scale n := by
            have := mul_le_mul_of_nonneg_left hb2 (by positivity : (0:ℝ) ≤ a^4)
            rwa [inv_pow, mul_inv_cancel₀ (by positivity)] at this
          nlinarith
        exact_mod_cast lt_of_le_of_lt h2' h1'
      · have : (2:ℝ) * d ≤ n := by nlinarith
        exact_mod_cast this
    obtain ⟨hlo, hhi⟩ := logG_split n (Lf n) (Rf n) hLR hRn hwin
    have hmass := hM (Lf n) (Rf n) hLa hLR hRt
    rw [primeMass_eq _ _ hLR, abs_le] at hmass
    have h1' := (lt_div_iff₀ hs).mp h1
    have h2' := (div_lt_iff₀ hs).mp h2
    have h3' := (lt_div_iff₀ hs).mp h3
    have h4' := (div_lt_iff₀ hs).mp h4
    constructor
    · rw [lt_div_iff₀ hs]
      nlinarith [hmass.1, hmass.2]
    · rw [div_lt_iff₀ hs]
      nlinarith [hmass.1, hmass.2]
  apply tendsto_order.mpr
  constructor
  · intro a' ha'
    let γ := t/2 - a'
    have hγ : 0 < γ := by dsimp [γ]; linarith
    let a := min γ t / 2
    have ha0 : 0 < a := by dsimp [a]; positivity
    have hat : a < t := by
      have : min γ t ≤ t := min_le_right _ _
      dsimp [a]; linarith
    have haγ : a ≤ γ / 2 := by
      have : min γ t ≤ γ := min_le_left _ _
      dsimp [a]; linarith
    filter_upwards [key a ha0 hat (γ/4) (by positivity)] with n hn
    refine lt_of_le_of_lt ?_ hn.1
    dsimp [γ] at haγ ⊢
    linarith
  · intro b' hb'
    let γ := b' - t/2
    have hγ : 0 < γ := by dsimp [γ]; linarith
    let a := min γ t / 2
    have ha0 : 0 < a := by dsimp [a]; positivity
    have hat : a < t := by
      have : min γ t ≤ t := min_le_right _ _
      dsimp [a]; linarith
    have haγ : a ≤ γ / 2 := by
      have : min γ t ≤ γ := min_le_left _ _
      dsimp [a]; linarith
    filter_upwards [key a ha0 hat (γ/4) (by positivity)] with n hn
    refine lt_of_lt_of_le hn.2 ?_
    dsimp [γ] at haγ ⊢
    linarith

/-- Theorem 3 of the written proof: log G_n / n^(1/3) → C/2. -/
theorem gcd_limit : GcdLimit :=
  gcd_limit_from_density UpperPhase.stop_unconditional.1 density

#check @density
#check @gcd_limit
#print axioms density
#print axioms gcd_limit
end AsalSecim.Gn3
