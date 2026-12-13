module

public import StoppingPrime.SecondPhase

@[expose] public section

namespace AsalSecim.SquareBoundary
open Filter Finset ArithmeticFunction AsalSecim.PrimeSums
open scoped Topology
noncomputable section

theorem first_frequency_subwindows (L R : ℕ→ℕ)
    (hL : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^(1/4:ℝ)≤ L n)
    (hR : ∀ᶠ n : ℕ in atTop, (R n:ℝ)≤(n:ℝ)^(91/100:ℝ)) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n:ℕ in atTop, ∀ u v : ℕ, L n≤ u → v≤ R n →
      ∀ k l : ℤ, k≠0 → |(k:ℝ)|≤(n:ℝ)^(1/100:ℝ) → |(l:ℝ)|≤(n:ℝ)^(1/100:ℝ) →
      ‖freqWindow vonMangoldt u v ((n:ℝ)/2*k) ((n:ℝ)/2*l)‖ ≤
        30*((dyadic (R n):ℝ)+1)^2*(1+Real.log (2*(n:ℝ)))*(n:ℝ)^(-η) := by
  -- Choose the worst finite subwindow and frequency, then apply the sequential theorem.
  classical
  let K := fun n:ℕ => ⌊(n:ℝ)^(1/100:ℝ)⌋₊
  let I := fun n:ℕ => Icc (-(K n:ℤ)) (K n:ℤ)
  let S := fun n:ℕ => (((Icc (L n) (R n) ×ˢ Icc 0 (R n)) ×ˢ ((I n).erase 0 ×ˢ I n)))
  let val := fun (n:ℕ) (p : (ℕ×ℕ)×(ℤ×ℤ)) =>
    ‖freqWindow vonMangoldt p.1.1 p.1.2 ((n:ℝ)/2*p.2.1) ((n:ℝ)/2*p.2.2)‖
  let pick := fun n => if h : (S n).Nonempty then Classical.choose (Finset.exists_max_image (S n) (val n) h)
    else ((L n,0),(1,0))
  have best (n : ℕ) (hs : (S n).Nonempty) : pick n∈S n ∧ ∀ p∈S n, val n p≤ val n (pick n) := by
    simp only [pick,dif_pos hs]
    exact Classical.choose_spec (Finset.exists_max_image (S n) (val n) hs)
  have corners (n : ℕ) : L n≤(pick n).1.1 ∧ (pick n).1.2≤ R n := by
    by_cases hs : (S n).Nonempty
    · obtain ⟨hp,_⟩ := best n hs
      exact ⟨(mem_Icc.mp (mem_product.mp (mem_product.mp hp).1).1).1,
        (mem_Icc.mp (mem_product.mp (mem_product.mp hp).1).2).2⟩
    · simp [pick,hs]
  have HI := integer_frequency_window (fun n => (pick n).1.1) (fun n => (pick n).1.2)
    (by filter_upwards [hL] with n h; exact h.trans (by exact_mod_cast (corners n).1))
    (by filter_upwards [hR] with n h; exact (show ((pick n).1.2:ℝ)≤ R n by exact_mod_cast (corners n).2).trans h)
  obtain ⟨η,hη,hbest⟩ := HI
  refine ⟨η,hη,?_⟩
  filter_upwards [hbest,eventually_ge_atTop 1] with n hh hn
  intro u v hu hv k l hk hak hal
  have hn' : (1:ℝ)≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg (by linarith : (1:ℝ)≤2*n)
  by_cases huu : u≤ R n
  · have mem (a:ℤ) : a∈I n ↔ |(a:ℝ)|≤(n:ℝ)^(1/100:ℝ) := by
      rw [show |(a:ℝ)|=(a.natAbs:ℝ) by rw [Nat.cast_natAbs,Int.cast_abs],
        ←Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) (1/100:ℝ))]
      simp only [I,mem_Icc]
      change (-((K n):ℤ) ≤ a ∧ a≤ K n) ↔ a.natAbs ≤ K n
      omega
    have hp : ((u,v),(k,l))∈S n := mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu,huu⟩,
      mem_Icc.mpr ⟨Nat.zero_le _,hv⟩⟩,mem_product.mpr ⟨mem_erase.mpr ⟨hk,(mem k).mpr hak⟩,(mem l).mpr hal⟩⟩
    obtain ⟨hmem,hle⟩ := best n ⟨_,hp⟩
    have hh' := mem_product.mp (mem_product.mp hmem).2
    have hleft := mem_erase.mp hh'.1
    have hb := hh _ _ hleft.1 ((mem _).mp hleft.2) ((mem _).mp hh'.2)
    apply ((hle _ hp).trans hb).trans
    have hmono : (dyadic ((pick n).1.2):ℝ)≤ dyadic (R n) := by exact_mod_cast Nat.log_mono_right (corners n).2
    gcongr
  · have he : Ioc u v=∅ := Ioc_eq_empty (by omega)
    simp only [freqWindow,he,sum_empty,norm_zero]
    positivity

#print axioms first_frequency_subwindows
end
end AsalSecim.SquareBoundary

namespace AsalSecim.PrimeSums
open Filter Finset ArithmeticFunction
open scoped Topology
noncomputable section

theorem log_frequency_weight (m : ℕ) (η : ℝ) (hη : 0<η) :
    Tendsto (fun n:ℕ => (1+Real.log (2*(n:ℝ)))^m*(n:ℝ)^(-η)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hnat).eventually (eventually_ge_atTop (1:ℝ))
  have hh : Tendsto (fun n:ℕ => (Real.log n)^m/(n:ℝ)^η) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((isLittleO_log_rpow_rpow_atTop m hη).tendsto_div_nhds_zero.comp hnat)
  have hlim := hh.const_mul ((2+Real.log 2)^m)
  rw [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h₁ : (1:ℝ)≤ n := by exact_mod_cast hn
    have h₂ := Real.log_nonneg (by linarith : (1:ℝ)≤2*n)
    positivity
  · filter_upwards [hlog,eventually_ge_atTop (1:ℕ)] with n h hn
    change 1≤ Real.log n at h
    have hn' : (0:ℝ)< n := by exact_mod_cast hn
    have h₂ := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    have hc : 1+Real.log (2*(n:ℝ))≤(2+Real.log 2)*Real.log n := by
      rw [Real.log_mul (by norm_num) hn'.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr h) h₂]
    have h₃ : 0≤1+Real.log (2*(n:ℝ)) := by
      rw [Real.log_mul (by norm_num) hn'.ne']; linarith
    rw [Real.rpow_neg hn'.le]
    calc
      _ ≤ ((2+Real.log 2)*Real.log n)^m*((n:ℝ)^η)⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ hc m) (by positivity)
      _ = _ := by rw [mul_pow]; ring

theorem log_mode_budget (R : ℕ→ℕ) (hR : ∀ᶠ n in atTop, R n≤ n) (m : ℕ) (η : ℝ) (hη : 0<η) :
    Tendsto (fun n:ℕ => (1+Real.log (2*(n:ℝ)))^m*
      (30*((dyadic (R n):ℝ)+1)^2*(1+Real.log (2*(n:ℝ)))*(n:ℝ)^(-η))) atTop (𝓝 0) := by
  let C := 1+(Real.log 2)⁻¹
  have hC : 0< C := by dsimp [C]; positivity
  have H := (log_frequency_weight (m+3) η hη).const_mul (30*C^2)
  rw [mul_zero] at H
  apply squeeze_zero' _ _ H
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h₁ : (1:ℝ)≤ n := by exact_mod_cast hn
    have hlog := Real.log_nonneg (by linarith : (1:ℝ)≤2*n)
    positivity
  · filter_upwards [hR,eventually_ge_atTop (1:ℕ)] with n hRn hn
    let W := 1+Real.log (2*(n:ℝ))
    have hx : (0:ℝ)< n := by exact_mod_cast hn
    have hlog := Real.log_le_log hx (by linarith : (n:ℝ)≤2*n)
    have hw : 0≤ W := by
      dsimp [W]; rw [Real.log_mul (by norm_num) hx.ne']
      have h₁ := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ)≤ n)
      have h₂ := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
      linarith
    have h₃ := (dyadic_log_bound (R n) n hRn hn).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hC.le)
    calc
      _ ≤ W^m*(30*(C*W)^2*W*(n:ℝ)^(-η)) := by
        change W^m*(30*((dyadic (R n):ℝ)+1)^2*W*(n:ℝ)^(-η)) ≤ _
        gcongr
      _ = _ := by change _=30*C^2*(W^(m+3)*(n:ℝ)^(-η)); rw [pow_add]; ring

#print axioms log_mode_budget
end
end AsalSecim.PrimeSums

namespace AsalSecim.SquareBoundary
open Finset
noncomputable section

def quotientSquare (n d : ℕ) := n/(d^2)
def halfQuotient (n d : ℕ) : ℝ := if quotientSquare n d % 2=0 then 1 else -1

theorem slice_as_interval (n S R k : ℕ) (t : Finset ℕ)
    (ht : t=(Ioc S R).filter (fun d => quotientSquare n d=k)) (hne : t.Nonempty) :
    t=Ioc (t.min' hne-1) (t.max' hne) ∧ S≤ t.min' hne-1 ∧ t.max' hne≤ R := by
  let lo := t.min' hne
  let hi := t.max' hne
  have h₁ := t.min'_mem hne
  have h₂ := t.max'_mem hne
  change lo∈t at h₁
  change hi∈t at h₂
  rw [ht] at h₁ h₂
  obtain ⟨hlo,hlq⟩ := mem_filter.mp h₁
  obtain ⟨hhi,hhq⟩ := mem_filter.mp h₂
  obtain ⟨hSl,hlR⟩ := mem_Ioc.mp hlo
  obtain ⟨hSh,hhR⟩ := mem_Ioc.mp hhi
  have hpos : 0< lo := by omega
  refine ⟨?_,by change S≤ lo-1; omega,hhR⟩
  ext d
  change d∈t ↔ d∈Ioc (lo-1) hi
  rw [mem_Ioc]
  constructor
  · intro hd
    have hb : lo≤ d := min'_le _ _ hd
    exact ⟨by omega,le_max' _ _ hd⟩
  · rintro ⟨hd,hd'⟩
    have hld : lo≤ d := by omega
    rw [ht]
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    have ha : quotientSquare n d ≤ quotientSquare n lo :=
      Nat.div_le_div_left (Nat.pow_le_pow_left hld 2) (by positivity)
    have hb : quotientSquare n hi ≤ quotientSquare n d :=
      Nat.div_le_div_left (Nat.pow_le_pow_left hd' 2) (by have : 0< d := hpos.trans_le hld; positivity)
    exact (ha.trans hlq.le).antisymm (hhq.ge.trans hb)

theorem sign_intervals (n S R : ℕ) (z : ℕ→ℂ) (E : ℝ) (hE : 0≤ E)
    (h : ∀ u≥ S, ∀ v≤ R, ‖∑ d∈Ioc u v,z d‖≤ E) :
    ‖∑ d∈Ioc S R, (halfQuotient n d:ℂ)*z d‖ ≤ (n/(S+1)^2+1:ℕ)*E := by
  let K := n/(S+1)^2+1
  have hs (d : ℕ) (hd : d∈Ioc S R) : quotientSquare n d∈range K := by
    apply mem_range.mpr
    have h₁ : S+1≤ d := (mem_Ioc.mp hd).1
    have h₂ := Nat.div_le_div_left (Nat.pow_le_pow_left h₁ 2) (by positivity : 0<(S+1)^2) (a:=n)
    unfold quotientSquare K
    omega
  rw [←sum_fiberwise_of_maps_to hs (fun d => (halfQuotient n d:ℂ)*z d)]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k∈range K, E := by
      apply sum_le_sum
      intro k hk
      let t := (Ioc S R).filter (fun d => quotientSquare n d=k)
      let sgn : ℝ := if k%2=0 then 1 else -1
      have he : (∑ d∈t,(halfQuotient n d:ℂ)*z d)=(sgn:ℂ)*∑ d∈t,z d := by
        rw [mul_sum]; apply sum_congr rfl; intro d hd
        simp only [halfQuotient,(mem_filter.mp hd).2,sgn]
      change ‖∑ d∈t,(halfQuotient n d:ℂ)*z d‖≤ E
      rw [he,norm_mul,show ‖(sgn:ℂ)‖=1 by dsimp [sgn]; split <;> norm_num,one_mul]
      rcases t.eq_empty_or_nonempty with ht|ht
      · simpa [ht] using hE
      · obtain ⟨hset,hlo,hhi⟩ := slice_as_interval n S R k t rfl ht
        rw [hset]; exact h _ hlo _ hhi
    _ = _ := by simp [K]

#print axioms sign_intervals
end
end AsalSecim.SquareBoundary

namespace AsalSecim.Bands
open Finset HalfApprox PrimeSums ArithmeticFunction AsalSecim.PhaseSum
open scoped Topology
noncomputable section

theorem mode_is_wave (k : ℤ) (x : ℝ) : mode k x=wave (k*x) := by
  unfold mode wave
  rw [AddCircle.fourier_coe_apply]; push_cast; ring_nf

theorem binary_wave (n d : ℕ) (k l : ℤ) :
    mode k (xPhase n d)*mode l (yPhase n d)=
      phaseAt (-(n:ℝ)/2*k) (-(n:ℝ)/2*l) d := by
  rw [mode_is_wave,mode_is_wave,←wave_add]
  unfold xPhase yPhase phaseAt
  congr 1; ring

def centered (m : ℕ) (x : ℝ) := smooth m x-1/2

def doubleSmooth (m s n L R : ℕ) :=
  ∑ d∈Ioc L R, ((-2)*(centered m (xPhase n d))*(centered s (yPhase n d))*(vonMangoldt d/d):ℝ)

theorem cardinal_modes (m : ℕ) : (((indices (2*m)).erase 0).card:ℝ)≤4*m+1 := by
  have h := card_le_card (erase_subset (0:ℤ) (indices (2*m)))
  have hc : (indices (2*m)).card=4*m+1 := by rw [indices,Int.card_Icc]; omega
  rw [hc] at h
  exact_mod_cast h

theorem double_smooth_expansion (m s n L R : ℕ) (E : ℝ) (hE : 0≤ E)
    (hb : ∀ k∈(indices (2*m)).erase 0, ∀ l∈(indices (2*s)).erase 0,
      ‖freqWindow vonMangoldt L R (-(n:ℝ)/2*k) (-(n:ℝ)/2*l)‖ ≤ E) :
    |doubleSmooth m s n L R| ≤ 2*(4*(m:ℝ)+1)*(4*(s:ℝ)+1)*E := by
  obtain ⟨a,ha,hea⟩ := centered_coefficients m
  obtain ⟨b,hb',heb⟩ := centered_coefficients s
  let S := (indices (2*m)).erase 0
  let T := (indices (2*s)).erase 0
  have hpair (d : ℕ) :
      (centered m (xPhase n d):ℂ)*(centered s (yPhase n d):ℂ) =
        ∑ k∈S, ∑ l∈T, (a k*b l)*(mode k (xPhase n d)*mode l (yPhase n d)) := by
    unfold centered
    rw [hea,heb,sum_mul]
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    apply sum_congr rfl; intro l hl; ring
  have he : (doubleSmooth m s n L R:ℂ) = (-2:ℂ)*∑ k∈S,∑ l∈T,
      (a k*b l)*freqWindow vonMangoldt L R (-(n:ℝ)/2*k) (-(n:ℝ)/2*l) := by
    unfold doubleSmooth freqWindow
    rw [Complex.ofReal_sum,mul_sum]
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    -- Reorder both mode indices so that d is the outermost index.
    conv_rhs => arg 2; ext l; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro d _
    push_cast
    rw [show (-2:ℂ)*(centered m (xPhase n d):ℂ)*(centered s (yPhase n d):ℂ) =
      -2*((centered m (xPhase n d):ℂ)*(centered s (yPhase n d):ℂ)) by ring,hpair]
    simp_rw [mul_sum,sum_mul,binary_wave]
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    apply sum_congr rfl; intro k _; ring
  have hh := congrArg (fun z:ℂ => ‖z‖) he
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul] at hh
  rw [hh]; norm_num
  have hcell (k : ℤ) (hk : k∈S) (l : ℤ) (hl : l∈T) :
      ‖(a k*b l)*freqWindow vonMangoldt L R (-(n:ℝ)/2*k) (-(n:ℝ)/2*l)‖≤ E := by
    rw [norm_mul,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hb _ hk _ hl)
    simpa using mul_le_mul (ha _ hk) (hb' _ hl) (norm_nonneg _) zero_le_one
  have hsum : ‖∑ k∈S,∑ l∈T,(a k*b l)*freqWindow vonMangoldt L R (-(n:ℝ)/2*k) (-(n:ℝ)/2*l)‖ ≤
      (4*(m:ℝ)+1)*((4*(s:ℝ)+1)*E) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _k∈S, ((4*(s:ℝ)+1)*E) := by
        apply sum_le_sum; intro k hk
        apply (norm_sum_le ..).trans
        calc
          _ ≤ ∑ _l∈T,E := sum_le_sum (fun l hl => hcell k hk l hl)
          _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (cardinal_modes s) hE
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (cardinal_modes m) (by positivity)
  linarith

#print axioms double_smooth_expansion
end
end AsalSecim.Bands

namespace AsalSecim.Bands
open Finset Filter HalfApprox PrimeSums ArithmeticFunction AsalSecim.SquareBoundary
open scoped Topology
noncomputable section

theorem second_bit_sign (n d : ℕ) (hd : 0< d) :
    1-2*bit (yPhase n d) = -halfQuotient n d := by
  have hh : Int.fract (yPhase n d)<1/2 ↔ quotientSquare n d%2=0 := by
    unfold yPhase quotientSquare
    rw [←Nat.cast_pow,sander_half_box n (d^2) (by positivity),←Nat.dvd_iff_mod_eq_zero,
      ←even_iff_two_dvd,Nat.even_div,Nat.div_eq_zero_iff,or_iff_right (by positivity : d^2≠0)]
  unfold bit halfQuotient
  by_cases he : quotientSquare n d%2=0
  · simp only [if_pos he,if_pos (hh.mpr he)]; norm_num
  · simp only [if_neg he,if_neg (mt hh.mp he)]; norm_num

def signedVM (m n L R : ℕ) := ∑ d∈Ioc L R, signedApprox m n d*(vonMangoldt d/d)

theorem signedVM_eq (m n L R : ℕ) :
    signedVM m n L R = seriesWindow vonMangoldt L R (signedApprox m n) := by
  have he : Ioc L R=Ico (L+1) (R+1) := by ext d; simp
  unfold signedVM seriesWindow
  rw [he,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_add_right]
  apply sum_congr rfl; intro d hd
  rw [show L+1+d=L+d+1 by omega]

theorem low_double_error (m h n L R : ℕ) :
    |signedVM m n L R-doubleSmooth m h n L R| ≤
      ∑ d∈Ioc L R,envelope h (yPhase n d)*(Real.log d/d) := by
  unfold signedVM doubleSmooth
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro d hd
  have hrange := approx_between m (xPhase n d)
  have hcen : |centered m (xPhase n d)|≤1/2 :=
    abs_le.mpr ⟨by unfold centered; linarith [hrange.1],by unfold centered; linarith [hrange.2]⟩
  have hweight : 0≤ vonMangoldt d/(d:ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hwt : vonMangoldt d/(d:ℝ)≤ Real.log d/d :=
    div_le_div_of_nonneg_right (vonMangoldt_le_log (n:=d)) (Nat.cast_nonneg _)
  have hf : signedApprox m n d*(vonMangoldt d/d) -
      -2*centered m (xPhase n d)*centered h (yPhase n d)*(vonMangoldt d/d) =
      -2*centered m (xPhase n d)*(bit (yPhase n d)-smooth h (yPhase n d))*(vonMangoldt d/d) := by
    unfold signedApprox centered; ring
  rw [hf,abs_mul,abs_mul,abs_mul,abs_of_nonneg hweight]
  norm_num
  have he := half_error h (yPhase n d)
  have hb : 2*|centered m (xPhase n d)|≤1 := by linarith
  apply mul_le_mul _ hwt hweight (by unfold envelope; positivity)
  simpa only [one_mul] using mul_le_mul hb he (abs_nonneg _) zero_le_one

#print axioms low_double_error
end
end AsalSecim.Bands

namespace AsalSecim.Bands
open Finset Filter HalfApprox PrimeSums ArithmeticFunction AsalSecim.SquareBoundary
open scoped Topology
noncomputable section

theorem first_signed_block (m n S R : ℕ) (E : ℝ) (hE : 0≤ E)
    (h : ∀ u≥ S, ∀ v≤ R, ∀ k∈(indices (2*m)).erase 0,
      ‖freqWindow vonMangoldt u v (-(n:ℝ)/2*k) 0‖≤ E) :
    |signedVM m n S R| ≤ (4*(m:ℝ)+1)*((n/(S+1)^2+1:ℕ)*E) := by
  obtain ⟨c,hc,hec⟩ := centered_coefficients m
  let K := (indices (2*m)).erase 0
  let z := fun k d => mode k (xPhase n d)*((vonMangoldt d:ℝ):ℂ)/(d:ℂ)
  have hcell (k : ℤ) (hk : k∈K) :
      ‖∑ d∈Ioc S R,(halfQuotient n d:ℂ)*z k d‖≤(n/(S+1)^2+1:ℕ)*E := by
    apply sign_intervals n S R _ E hE
    intro u hu v hv
    have eqn : (∑ d∈Ioc u v,z k d)=freqWindow vonMangoldt u v (-(n:ℝ)/2*k) 0 := by
      unfold freqWindow; apply sum_congr rfl; intro d hd
      have hh := binary_wave n d k 0
      have h0 : mode 0 (yPhase n d)=1 := by simp [mode]
      simp only [h0,mul_one,Int.cast_zero,mul_zero] at hh
      unfold z
      rw [←hh]; ring
    rw [eqn]
    exact h _ hu _ hv k hk
  have eqn : (signedVM m n S R:ℂ) =
      -(∑ k∈K,(c k)*∑ d∈Ioc S R,(halfQuotient n d:ℂ)*z k d) := by
    unfold signedVM
    rw [Complex.ofReal_sum]
    simp_rw [mul_sum]; rw [sum_comm,←sum_neg_distrib]
    apply sum_congr rfl; intro d hd
    have hp : 0< d := lt_of_le_of_lt (Nat.zero_le S) (mem_Ioc.mp hd).1
    simp only [signedApprox,second_bit_sign n d hp,Complex.ofReal_mul,Complex.ofReal_neg,hec,
      Complex.ofReal_div,Complex.ofReal_natCast]
    simp_rw [sum_mul]; rw [←sum_neg_distrib]
    apply sum_congr rfl; intro k hk; dsimp [z]; ring
  have hh := congrArg (fun z:ℂ => ‖z‖) eqn
  rw [Complex.norm_real,Real.norm_eq_abs,norm_neg] at hh
  rw [hh]; apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k∈K,((n/(S+1)^2+1:ℕ)*E) := by
      apply sum_le_sum; intro k hk
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc _ hk)).trans (hcell k hk)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (cardinal_modes m) (by positivity)

#print axioms first_signed_block
end
end AsalSecim.Bands

namespace AsalSecim.SquareBoundary
open Filter Finset
open scoped Topology
noncomputable section

def powerCut (n : ℕ) (δ : ℝ) := ⌊(n:ℝ)^(1/2-δ)⌋₊

theorem power_cut_bounds (n : ℕ) (δ : ℝ) (hn : 1≤ n) :
    (powerCut n δ:ℝ)≤(n:ℝ)^(1/2-δ) ∧
      ((n/(powerCut n δ+1)^2+1:ℕ):ℝ)≤(n:ℝ)^(2*δ)+1 := by
  have hx : (0:ℝ)< n := by exact_mod_cast hn
  have h₁ := Nat.lt_floor_add_one ((n:ℝ)^(1/2-δ))
  change (n:ℝ)^(1/2-δ)<(powerCut n δ:ℝ)+1 at h₁
  have hden : 0<(powerCut n δ+1:ℕ) := by omega
  have hcast : (((n/(powerCut n δ+1)^2):ℕ):ℝ) ≤ (n:ℝ)/((powerCut n δ:ℝ)+1)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self n ((powerCut n δ+1)^2)
  refine ⟨Nat.floor_le (Real.rpow_nonneg hx.le _),?_⟩
  push_cast
  apply add_le_add (hcast.trans _) le_rfl
  apply (div_le_iff₀ (by positivity)).mpr
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) h₁.le 2
  have he : (n:ℝ)^(2*δ)*((n:ℝ)^(1/2-δ))^2=n := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le,←Real.rpow_add hx,show 2*δ+(1/2-δ)*(2:ℕ)=1 by push_cast; ring,Real.rpow_one]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hx.le _))

theorem cut_sum {G : Type*} [AddCommMonoid G] (L S R : ℕ) (f : ℕ→G) :
    ∑ d∈Ioc L R,f d =
      (∑ d∈Ioc L (min S R),f d)+(∑ d∈Ioc (max L S) R,f d) := by
  have he : Ioc L R=Ioc L (min S R) ∪ Ioc (max L S) R := by ext d; simp; omega
  have hd : Disjoint (Ioc L (min S R)) (Ioc (max L S) R) := by
    rw [disjoint_left]; intro d h₁ h₂
    obtain ⟨_,h₁⟩ := mem_Ioc.mp h₁
    obtain ⟨h₂,_⟩ := mem_Ioc.mp h₂
    omega
  rw [he,sum_union hd]

#print axioms power_cut_bounds
end
end AsalSecim.SquareBoundary

namespace AsalSecim.Bands
open Filter Finset HalfApprox PrimeSums
open scoped Topology
noncomputable section

theorem smooth_degree_bounds (n : ℕ) (hn : 1≤ n) :
    let W := 1+Real.log (2*(n:ℝ))
    let h := smoothingOrder n
    1≤ W ∧ W^3≤(h:ℝ) ∧ (h:ℝ)≤3*W^3 ∧
    (4:ℝ)*(h^2:ℕ)+1≤37*W^6 ∧ 1/Real.sqrt ((h^2:ℕ)+1)≤1/W^3 := by
  let W := 1+Real.log (2*(n:ℝ))
  let h := smoothingOrder n
  have h₁ : (1:ℝ)≤ n := by exact_mod_cast hn
  have hw : 1≤ W := by dsimp [W]; linarith [Real.log_nonneg (by linarith : (1:ℝ)≤2*n)]
  have he : logSize n=W := by unfold logSize W; push_cast; rfl
  have hlow : W^3≤(h:ℝ) := by dsimp [h,smoothingOrder]; rw [he]; push_cast; linarith [Nat.le_ceil (W^3)]
  have hhi := Nat.ceil_lt_add_one (show 0≤ W^3 by positivity [zero_le_one.trans hw])
  have hW₃ : 1≤ W^3 := one_le_pow₀ hw
  have hup : (h:ℝ)≤3*W^3 := by dsimp [h,smoothingOrder]; rw [he]; push_cast; linarith
  have hW₆ : 1≤ W^6 := one_le_pow₀ hw
  refine ⟨hw,hlow,hup,?_,?_⟩
  · push_cast
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg h : (0:ℝ)≤ h) hup 2
    nlinarith only [hs,hW₆]
  · have hp : 0< W^3 := zero_lt_one.trans_le hW₃
    apply one_div_le_one_div_of_le hp
    apply hlow.trans
    apply Real.le_sqrt_of_sq_le
    push_cast; linarith

theorem smooth_degree_supported :
    ∀ᶠ n:ℕ in atTop, (2:ℝ)*(smoothingOrder n^2:ℕ)≤(n:ℝ)^(1/100:ℝ) := by
  have h := (log_frequency_weight 6 (1/100) (by norm_num)).const_mul 37
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1] with n hh hn
  have d := (smooth_degree_bounds n hn).2.2.2.1
  have hx : (0:ℝ)< n := by exact_mod_cast hn
  change 37*((1+Real.log (2*(n:ℝ)))^6*(n:ℝ)^(-(1/100:ℝ)))<1 at hh
  rw [Real.rpow_neg hx.le] at hh
  have hu := (div_lt_iff₀ (Real.rpow_pos_of_pos hx (1/100:ℝ))).mp
    (show 37*(1+Real.log (2*(n:ℝ)))^6/(n:ℝ)^(1/100:ℝ)<1 by simpa [div_eq_mul_inv,mul_assoc] using hh)
  linarith [(Nat.cast_nonneg (smoothingOrder n^2) : (0:ℝ)≤(smoothingOrder n^2:ℕ))]

theorem frequency_member (m : ℕ) (k : ℤ) (hk : k∈(indices (2*m)).erase 0) :
    k≠0 ∧ |(k:ℝ)|≤2*m := by
  have hh := mem_Icc.mp (mem_of_mem_erase hk : k∈indices (2*m))
  refine ⟨ne_of_mem_erase hk,abs_le.mpr ⟨?_,?_⟩⟩
  · exact_mod_cast hh.1
  · exact_mod_cast hh.2

#print axioms smooth_degree_supported
end
end AsalSecim.Bands

namespace AsalSecim.Bands
open Filter Finset HalfApprox PrimeSums
open scoped Topology
noncomputable section

def Wt (n : ℕ) := 1+Real.log (2*(n:ℝ))
def modeError (R : ℕ→ℕ) (η : ℝ) (n : ℕ) :=
  30*((dyadic (R n):ℝ)+1)^2*Wt n*(n:ℝ)^(-η)

theorem three_errors_vanish (R : ℕ→ℕ) (hR : ∀ᶠ n in atTop,R n≤ n)
    (η δ c : ℝ) (hη : 0<η) (hgap : 2*δ<η) (hc : 0< c) :
    Tendsto (fun n:ℕ =>
      2738*Wt n^12*modeError R η n+
      37*Wt n^6*(modeError R η n+(n:ℝ)^(2*δ)*modeError R η n)+
      (1+(Real.log 2)⁻¹)*(1/Wt n+10*(Wt n^2*(n:ℝ)^(-c)))) atTop (𝓝 0) := by
  have m₁ := (log_mode_budget R hR 12 η hη).const_mul 2738
  have m₂ := ((log_mode_budget R hR 6 η hη).add (log_mode_budget R hR 6 (η-2*δ) (by linarith))).const_mul 37
  have hnlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop := hnlim.const_mul_atTop (by norm_num)
  have hw : Tendsto Wt atTop atTop := tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp h2)
  have m₃ := ((tendsto_inv_atTop_zero.comp hw).add ((log_frequency_weight 2 c hc).const_mul 10)).const_mul (1+(Real.log 2)⁻¹)
  have mh := (m₁.add m₂).add m₃
  simp only [mul_zero,add_zero] at mh
  apply mh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (0:ℝ)< n := by exact_mod_cast hn
  have he : (n:ℝ)^(-(η-2*δ))=(n:ℝ)^(2*δ)*(n:ℝ)^(-η) := by rw [←Real.rpow_add hx]; congr 1; ring
  change 2738*(Wt n^12*modeError R η n)+37*(Wt n^6*modeError R η n+Wt n^6*modeError R (η-2*δ) n)+
      (1+(Real.log 2)⁻¹)*((Wt n)⁻¹+10*(Wt n^2*(n:ℝ)^(-c)))=_
  have e' : modeError R (η-2*δ) n=(n:ℝ)^(2*δ)*modeError R η n := by unfold modeError; rw [he]; ring
  rw [e',one_div]; ring

theorem dyadic_size (R n : ℕ) (hR : R≤ n) (hn : 1≤ n) :
    (dyadic R:ℝ)+1 ≤ (1+(Real.log 2)⁻¹)*Wt n := by
  have h := dyadic_log_bound R n hR hn
  apply h.trans
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Wt; apply add_le_add_right
  exact Real.log_le_log hn' (by linarith)

#print axioms three_errors_vanish
end
end AsalSecim.Bands

namespace AsalSecim.SquareBoundary
open Filter Finset HalfApprox ReciprocalKernel PhaseSum
open scoped Topology
noncomputable section

theorem envelope_unfold (m : ℕ) (x : ℝ) :
    envelope m x=(Real.cos (2*Real.pi*x)^2)^m := by
  unfold envelope phase
  rw [show 2*Real.pi*Int.fract x = 2*Real.pi*x-(⌊x⌋:ℝ)*(2*Real.pi) by unfold Int.fract; ring,
      Real.cos_sub_int_mul_two_pi]

theorem shifted_square_sum (P A B : ℕ) (a E : ℝ) (hP : P≤ A) (hab : A≤ B) (hB : B≤2*P)
    (h : ∀ N≤ P, ‖∑ j∈range N,wave (a/((P:ℝ)+j)^2)‖≤ E) :
    ‖∑ d∈Ico A B, wave (a/(d:ℝ)^2)‖≤2*E := by
  have pref (T : ℕ) (ht : T≤2*P) : ‖∑ d∈Ico P T,wave (a/(d:ℝ)^2)‖≤ E := by
    rw [sum_Ico_eq_sum_range]
    simpa only [Nat.cast_add,add_comm] using h (T-P) (by omega)
  have he := sum_Ico_consecutive (fun d:ℕ => wave (a/(d:ℝ)^2)) hP hab
  have he' : (∑ d∈Ico A B,wave (a/(d:ℝ)^2))=
      (∑ d∈Ico P B,wave (a/(d:ℝ)^2))-(∑ d∈Ico P A,wave (a/(d:ℝ)^2)) := by rw [←he]; abel
  rw [he']; exact (norm_sub_le ..).trans (by linarith [pref B hB,pref A (hab.trans hB)])

theorem envelope_dyadic_window (δ : ℝ) (hδ : 0<δ) (hd : δ≤1/4) :
    ∃ c : ℝ, 0< c ∧ ∀ᶠ n : ℕ in atTop, ∀ (P A B m : ℕ),
      (n:ℝ)^(1/4:ℝ)≤ P → (P:ℝ)≤(n:ℝ)^(1/2-δ) → P≤ A → A≤ B → B≤2*P →
      (m:ℝ)≤(n:ℝ)^(1/100:ℝ) →
      ∑ d∈Ico A B,envelope m (yPhase n d) ≤
        (P:ℝ)*(1/Real.sqrt (m+1)+10*(n:ℝ)^(-c)) := by
  obtain ⟨c,hc,H⟩ := square_paper_prefix δ hδ hd
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hh hn
  intro P A B m hP hS hPA hab hBP hm
  have hpos : (0:ℝ)< n := by exact_mod_cast hn
  have hp := envelope_mean m (Ico A B) (yPhase n) (10*(P:ℝ)*(n:ℝ)^(-c)) (by positivity)
  have hb (j : ℕ) (hj : j∈range (2*m+1)) (hne : j≠m) :
      ‖∑ d∈Ico A B,wave ((2*(j:ℝ)-2*m)*yPhase n d)‖≤10*(P:ℝ)*(n:ℝ)^(-c) := by
    let a := ((j:ℝ)-m)*n
    have harg (d : ℕ) : (2*(j:ℝ)-2*m)*yPhase n d=a/(d:ℝ)^2 := by unfold yPhase a; ring
    simp_rw [harg]
    have hj' : j≤2*m := by simpa using hj
    have hdiff : 1≤|(j:ℝ)-m| := by
      rcases lt_or_gt_of_ne hne with h|h
      · rw [abs_of_nonpos (by exact_mod_cast (show (j:ℤ)-(m:ℤ)≤0 by omega))]
        have hh' : (j:ℝ)+1≤ m := by exact_mod_cast (show j+1≤ m by omega)
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        have hh' : (m:ℝ)+1≤ j := by exact_mod_cast (show m+1≤ j by omega)
        linarith
    have hu : |(j:ℝ)-m|≤ m := by
      have ht : (j:ℝ)≤2*m := by exact_mod_cast hj'
      exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg j : (0:ℝ)≤ j)],by linarith⟩
    have hlow : (n:ℝ)≤|a| := by
      unfold a; rw [abs_mul,abs_of_nonneg hpos.le]; exact le_mul_of_one_le_left hpos.le hdiff
    have hhi : |a|≤(n:ℝ)^(101/100:ℝ) := by
      unfold a; rw [abs_mul,abs_of_nonneg hpos.le]
      calc
        _ ≤ (n:ℝ)^(1/100:ℝ)*n := mul_le_mul_of_nonneg_right (hu.trans hm) hpos.le
        _ = _ := by rw [←Real.rpow_add_one hpos.ne']; norm_num
    have he := shifted_square_sum P A B a (5*(P:ℝ)*(n:ℝ)^(-c)) hPA hab hBP
      (fun N hN => hh P N a hP hS hN hlow hhi)
    linarith
  have hcard : ((Ico A B).card:ℝ)≤ P := by rw [Nat.card_Ico]; exact_mod_cast (show B-A≤ P by omega)
  calc
    _ ≤ ((Ico A B).card:ℝ)/Real.sqrt (m+1)+10*(P:ℝ)*(n:ℝ)^(-c) := by simpa only [envelope_unfold] using hp hb
    _ ≤ (P:ℝ)/Real.sqrt (m+1)+10*(P:ℝ)*(n:ℝ)^(-c) := by gcongr
    _ = _ := by ring

#print axioms envelope_dyadic_window
end
end AsalSecim.SquareBoundary

namespace AsalSecim.SquareBoundary
open Filter Finset HalfApprox PrimeSums
open scoped Topology
noncomputable section

theorem envelope_total_window (δ : ℝ) (hδ : 0<δ) (hd : δ≤1/4) :
    ∃ c : ℝ, 0< c ∧ ∀ᶠ n : ℕ in atTop, ∀ (L R m : ℕ),
      4*(n:ℝ)^(1/4:ℝ)≤ L → (R:ℝ)≤(n:ℝ)^(1/2-δ) → R≤ n →
      (m:ℝ)≤(n:ℝ)^(1/100:ℝ) →
      ∑ d∈Ioc L R,envelope m (yPhase n d)*(Real.log d/d) ≤
        ((dyadic R:ℝ)+1)*Real.log (2*(n:ℝ))*(1/Real.sqrt (m+1)+10*(n:ℝ)^(-c)) := by
  classical
  obtain ⟨c,hc,H⟩ := envelope_dyadic_window δ hδ hd
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hg hn
  intro L R m hL hR hRn hm
  let F := fun d:ℕ => envelope m (yPhase n d)*(Real.log d/d)
  let E := 1/Real.sqrt (m+1)+10*(n:ℝ)^(-c)
  have hn' : (1:ℝ)≤ n := by exact_mod_cast hn
  have hlog : 0≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hE : 0≤ E := by dsimp [E]; positivity
  have hs : ∑ d∈Ioc L R,F d=∑ i∈range (dyadic R+1), ∑ d∈(Ioc L R).filter (fun d=> dyadic d=i), F d := by
    symm; apply sum_fiberwise_of_maps_to; intro d hd'
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp hd').2))
  have cell (i : ℕ) : ∑ d∈(Ioc L R).filter (fun d=> dyadic d=i), F d≤ Real.log (2*(n:ℝ))*E := by
    let P := 2^i
    let A := max P (L+1)
    let B := min (2*P) (R+1)
    have hP : 0< P := by dsimp [P]; positivity
    have heq : (Ioc L R).filter (fun d=> dyadic d=i) = Ico A B := by
      ext d
      simp only [mem_filter,mem_Ioc,mem_Ico,A,B]
      by_cases h : 0< d
      · rw [dyadic_mem h,pow_succ]; dsimp [P]; omega
      · have hd0 : d=0 := by omega
        subst d; simp
    rw [heq]
    by_cases ha : A< B
    · have hAL : L< A := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
      have hBP : B≤2*P := min_le_left .. 
      have hPA : P≤ A := le_max_left .. 
      have hAR : A≤ R := by have := (min_le_right (2*P) (R+1)); change B≤ R+1 at this; omega
      have hp' : (n:ℝ)^(1/4:ℝ)≤ P := by
        have h₁ : L<2*P := by omega
        have h₂ : (L:ℝ)<2*P := by exact_mod_cast h₁
        linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (1/4:ℝ)]
      have hS : (P:ℝ)≤(n:ℝ)^(1/2-δ) := (by exact_mod_cast (hPA.trans hAR) : (P:ℝ)≤ R).trans hR
      have htotal := hg P A B m hp' hS hPA ha.le hBP hm
      have hpr : (0:ℝ)< P := by exact_mod_cast hP
      calc
        _ ≤ ∑ d∈Ico A B,envelope m (yPhase n d)*(Real.log (2*(n:ℝ))/P) := by
          apply sum_le_sum; intro d hmem
          obtain ⟨ha',hb'⟩ := mem_Ico.mp hmem
          have hPd : (P:ℝ)≤ d := by exact_mod_cast hPA.trans ha'
          have hdn : d≤ n := by have := min_le_right (2*P) (R+1); change B≤ R+1 at this; omega
          apply mul_le_mul_of_nonneg_left _ (by unfold envelope; positivity)
          exact div_le_div₀ hlog (Real.log_le_log (hpr.trans_le hPd) (by
            have hd' : (d:ℝ)≤ n := by exact_mod_cast hdn
            linarith)) hpr hPd
        _ = (∑ d∈Ico A B,envelope m (yPhase n d))*(Real.log (2*(n:ℝ))/P) := by rw [sum_mul]
        _ ≤ ((P:ℝ)*E)*(Real.log (2*(n:ℝ))/P) := mul_le_mul_of_nonneg_right htotal (div_nonneg hlog hpr.le)
        _ = _ := by field_simp <;> ring
    · rw [Ico_eq_empty_of_le (le_of_not_gt ha),sum_empty]; exact mul_nonneg hlog hE
  change ∑ d∈Ioc L R,F d≤_
  rw [hs]
  apply (sum_le_sum (fun i _ => cell i)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
  ring

#print axioms envelope_total_window
end
end AsalSecim.SquareBoundary

namespace AsalSecim.Bands
open Filter Finset HalfApprox PrimeSums ArithmeticFunction SquareBoundary
open scoped Topology
noncomputable section

theorem low_unconditional : LowPrimeEstimate paperK := by
  apply low_from_one_smooth_sum
  intro t ht
  let L := fun n => baseCut n t
  let R := sliceEnd
  obtain ⟨hL,hRgeom⟩ := paper_frequency_geometry t ht
  obtain ⟨η,hη,hfreq⟩ := first_frequency_subwindows L R hL hRgeom
  let δ := min (η/4) (1/8)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ≤1/4 := (min_le_right ..).trans (by norm_num)
  have hgap : 2*δ<η := by have hh : δ≤η/4 := min_le_left ..; linarith
  obtain ⟨c,hc,hboundary⟩ := envelope_total_window δ hδ hδ'
  have hRn : ∀ᶠ n in atTop,R n≤ n := (slice_geometry 0 (by norm_num) (by norm_num)).mono (fun n h => h.2.2.1)
  have hLlim : Tendsto L atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)).const_mul_atTop (by linarith)
  have htail := prime_to_vonMangoldt L R targetWeight hLlim (fun n d => (signed_bound _ n d).trans (by norm_num))
  have hz : Tendsto (fun n => seriesWindow vonMangoldt (L n) (R n) (targetWeight n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (three_errors_vanish R hRn η δ c hη hgap hc)
    filter_upwards [hL,hfreq,hboundary,hRn,smooth_degree_supported,eventually_ge_atTop 1] with n hLo hf hb hRn hsupp hn
    let S := powerCut n δ
    let b := min S (R n)
    let a := max (L n) S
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
    have hE : 0≤ E := by dsimp [E,modeError]; change 0≤30*((dyadic (R n):ℝ)+1)^2*W*(n:ℝ)^(-η); positivity
    have fbound (u v : ℕ) (hu : L n≤ u) (hv : v≤ R n) (k l : ℤ)
        (hk : k∈(indices (2*m)).erase 0) (hl : |(l:ℝ)|≤(n:ℝ)^(1/100:ℝ)) :
        ‖freqWindow vonMangoldt u v (-(n:ℝ)/2*k) (-(n:ℝ)/2*l)‖≤ E := by
      obtain ⟨h₁,h₂⟩ := frequency_member m k hk
      have hh := hf u v hu hv (-k) (-l) (neg_ne_zero.mpr h₁) (by simpa using h₂.trans hsupp) (by simpa using hl)
      change ‖freqWindow vonMangoldt u v ((n:ℝ)/2*((-k:ℤ):ℝ)) ((n:ℝ)/2*((-l:ℤ):ℝ))‖≤ E at hh
      simpa only [Int.cast_neg,mul_neg,neg_div,neg_mul] using hh
    have hdouble := double_smooth_expansion m m n (L n) b E hE
      (fun k hk l hl => fbound _ _ le_rfl (min_le_right ..) k l hk ((frequency_member m l hl).2.trans hsupp))
    have htop := first_signed_block m n a (R n) E hE (fun u hu v hv k hk => by
      simpa only [Int.cast_zero,mul_zero] using fbound u v ((le_max_left ..).trans hu) hv k 0 hk (by simp; positivity))
    have hcut := power_cut_bounds n δ hn
    have hcount : ((n/(a+1)^2+1:ℕ):ℝ)≤(n:ℝ)^(2*δ)+1 := by
      apply le_trans _ hcut.2
      exact_mod_cast Nat.succ_le_succ (Nat.div_le_div_left (by dsimp [a]; gcongr; exact le_max_right ..) (by positivity))
    have hcen := (smooth_degree_bounds n hn).2.2.2.2
    have hb' := hb (L n) b m hLo ((by exact_mod_cast min_le_left S (R n) : (b:ℝ)≤ S).trans hcut.1)
      ((min_le_right ..).trans hRn) (by apply le_trans _ hsupp; change (m:ℝ)≤2*(m:ℝ); linarith [(Nat.cast_nonneg m : (0:ℝ)≤ m)])
    have hbd : |signedVM m n (L n) b-doubleSmooth m m n (L n) b| ≤ C*(1/W+10*(W^2*(n:ℝ)^(-c))) := by
      apply (low_double_error ..).trans (hb'.trans _)
      have hdy := dyadic_size b n ((min_le_right ..).trans hRn) hn
      have hlog : Real.log (2*(n:ℝ))≤ W := by dsimp [W,Wt]; linarith
      have hn1 : (1:ℝ)≤ n := by exact_mod_cast hn
      have hlog0 : 0≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
      change (dyadic b:ℝ)+1≤ C*W at hdy
      change 1/Real.sqrt ((m:ℝ)+1)≤1/W^3 at hcen
      calc
        _ ≤ (C*W)*W*(1/W^3+10*(n:ℝ)^(-c)) := by gcongr
        _ = _ := by field_simp [hWpos.ne'] <;> ring
    have hd' : |doubleSmooth m m n (L n) b|≤2738*W^12*E := by
      apply hdouble.trans
      change 2*D*D*E≤_
      have hh := pow_le_pow_left₀ hd0 hD 2
      apply mul_le_mul_of_nonneg_right _ hE
      nlinarith only [hh]
    have htop' : |signedVM m n a (R n)|≤37*W^6*(E+(n:ℝ)^(2*δ)*E) := by
      apply htop.trans
      change D*(_*E)≤_
      calc
        _ ≤ (37*W^6)*(((n:ℝ)^(2*δ)+1)*E) := by gcongr
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    change |seriesWindow vonMangoldt (L n) (R n) (signedApprox m n)|≤_
    rw [←signedVM_eq]
    have he : signedVM m n (L n) (R n)=signedVM m n (L n) b+signedVM m n a (R n) := cut_sum _ S _ _
    rw [he]
    apply (abs_add_le ..).trans
    have hh := abs_add_le (signedVM m n (L n) b-doubleSmooth m m n (L n) b) (doubleSmooth m m n (L n) b)
    rw [sub_add_cancel] at hh
    change _≤2738*W^12*E+37*W^6*(E+(n:ℝ)^(2*δ)*E)+C*(1/W+10*(W^2*(n:ℝ)^(-c)))
    linarith only [hh,hd',hbd,htop']
  simpa [targetWeight,L,R] using htail.add hz

#print axioms low_unconditional
end
end AsalSecim.Bands

namespace AsalSecim
theorem stop_from_upper_only (upper : HighPrimeEstimate paperK) : StopLimit ∧ ExistsEventually :=
  stop_and_prime_from_windows upper Bands.low_unconditional
#print axioms stop_from_upper_only
end AsalSecim
