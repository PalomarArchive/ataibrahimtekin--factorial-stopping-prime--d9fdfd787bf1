module

public import StoppingPrime.UpperRange

@[expose] public section

namespace AsalSecim.ReciprocalKernel
open Finset
noncomputable section

/-- With frequency F = X/(QM), any T bounded by sqrt F and Q
gives a saving of sqrt T even for independently truncated rows. -/
theorem upper_gap_saving (M Q : ℕ) (X T : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ)
    (hQ : 0<Q) (hM : 0<M) (hT : 0<T) (htQ : T≤(Q:ℝ))
    (hF : (Q:ℝ)*M*T^2≤X) (hsmall : 2*X≤Q*(M:ℝ)^2)
    (ha : ∀ d∈range Q, ‖a d‖≤1) (hb : ∀ j∈range M, ‖b j‖≤1) :
    ‖∑ j∈range M, b j*∑ d∈range Q, a d*bandWave X 0 Q M l e d j‖ ≤
      ((M:ℝ)*Q)*Real.sqrt ((4+8*(3+5*Real.pi))/T) := by
  let q := ⌈(Q:ℝ)/T⌉₊
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
  have hX : 0<X := (by positivity : 0<(Q:ℝ)*M*T^2).trans_le hF
  have hq0 : 0<q := Nat.ceil_pos.mpr (div_pos hQ' hT)
  have hq' : (0:ℝ)<q := by exact_mod_cast hq0
  have hl : (Q:ℝ)≤q*T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
  have hu : (q:ℝ)*T≤2*Q := by
    have hh := Nat.ceil_lt_add_one (div_nonneg hQ'.le hT.le : 0≤(Q:ℝ)/T)
    have hz := (mul_lt_mul_of_pos_right hh hT)
    rw [add_mul,div_mul_cancel₀ _ hT.ne',one_mul] at hz
    linarith
  let C := 8*(3+5*Real.pi)
  have hc : 0≤C := by dsimp [C]; positivity
  have hg : (M:ℝ)*Q^2*T≤X*q := by
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0≤(M:ℝ)*Q*T by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hF hq'.le
    nlinarith only [h₁,h₂]
  have hbnd : C*(M:ℝ)^2*Q^2/(X*q)≤C*M/T := by
    apply (div_le_div_iff₀ (by positivity) hT).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hg (show 0≤C*M by positivity)]
  have hn := upper_bilinear M Q q X l e a b hQ hM hq0 hX hsmall ha hb
  have hnear : 2*(q:ℝ)*M≤4*(M:ℝ)*Q/T := by
    apply (le_div_iff₀ hT).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu hM'.le]
  have hrow := add_le_add hnear (mul_le_mul_of_nonneg_left hbnd hQ'.le)
  have hx := hn.trans (mul_le_mul_of_nonneg_left hrow (show 0≤(M:ℝ)*Q by positivity))
  have hh : (M:ℝ)*Q*(4*M*Q/T+Q*(C*M/T))=((M:ℝ)*Q)^2*((4+C)/T) := by ring
  rw [hh] at hx
  have hs := Real.sq_sqrt (show 0≤(4+C)/T by positivity)
  change _ ≤ ((M:ℝ)*Q)*Real.sqrt ((4+C)/T)
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,hs]

#print axioms upper_gap_saving
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset
noncomputable section

theorem tail_normalized (M Q : ℕ) (X T : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ) (A B : ℝ)
    (hQ₀ : 0<Q) (hM : 0<M) (hT : 0<T) (htQ : T≤(Q:ℝ))
    (hF : (Q:ℝ)*M*T^2≤X) (hsmall : 2*X≤Q*(M:ℝ)^2) (hA : 0<A) (hB : 0<B)
    (ha : ∀ d∈range Q, ‖a d‖≤A/Q) (hb : ∀ j∈range M, ‖b j‖≤B/M) :
    ‖∑ d∈range Q, a d*∑ j∈range M, b j*bandWave X 0 Q M l e d j‖ ≤
      A*B*Real.sqrt ((4+8*(3+5*Real.pi))/T) := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ₀
  let p := A/(Q:ℝ)
  let q := B/(M:ℝ)
  have h₁ : 0<p := div_pos hA hq
  have h₂ : 0<q := div_pos hB hm
  let an := fun d => a d/(p:ℂ)
  let bn := fun j => b j/(q:ℂ)
  have hn := upper_gap_saving M Q X T l e an bn hQ₀ hM hT htQ hF hsmall
    (by intro d hd; dsimp [an]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₁]
        exact (div_le_one h₁).mpr (ha d hd))
    (by intro j hj; dsimp [bn]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₂]
        exact (div_le_one h₂).mpr (hb j hj))
  have he : (∑ d∈range Q, a d*∑ j∈range M, b j*bandWave X 0 Q M l e d j) =
      ((p:ℂ)*(q:ℂ))*(∑ j∈range M, bn j*∑ d∈range Q, an d*bandWave X 0 Q M l e d j) := by
    simp_rw [mul_sum]
    rw [sum_comm (s:=range Q)]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro d _
    dsimp [an,bn]
    have hp' : (p:ℂ)≠0 := by exact_mod_cast h₁.ne'
    have hq' : (q:ℂ)≠0 := by exact_mod_cast h₂.ne'
    field_simp <;> ring
  rw [he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos h₁,abs_of_pos h₂]
  apply (mul_le_mul_of_nonneg_left hn (mul_nonneg h₁.le h₂.le)).trans_eq
  dsimp [p,q]; field_simp <;> ring


#print axioms tail_normalized
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

set_option maxHeartbeats 1400000 in
theorem tail_type_one_variation (Q M : ℕ) (X : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ)
    (hQ : 0<Q) (hM : 0<M) (hX : 0<X) (hsmall : 2*X≤Q*(M:ℝ)^2) :
    ‖∑ d∈range Q, a d*∑ j∈range M, b j*bandWave X 0 Q M l e d j‖ ≤
      (∑ d∈range Q,‖a d‖)*(24*(1/2+Real.pi/8)*M^2*Q/X)*
      (‖b M‖+∑ j∈range M,‖b (j+1)-b j‖) := by
  let E := 12*(1/2+Real.pi/8)*(M:ℝ)^2*Q/X
  let G := ‖b M‖+∑ j∈range M,‖b (j+1)-b j‖
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
  have hrow (d : ℕ) (hd : d<Q) : ‖∑ j∈range M,b j*bandWave X 0 Q M l e d j‖≤2*E*G := by
    let u := (Q:ℝ)+d
    have hu : 0<u := by dsimp [u]; positivity
    have huQ : u≤2*Q := by
      have h : (d:ℝ)≤Q := by exact_mod_cast hd.le
      dsimp [u]; linarith
    have hsize : X/u≤(M:ℝ)^2/2 := by
      apply (div_le_iff₀ hu).mpr
      dsimp [u]
      nlinarith only [hsmall,mul_nonneg (sq_nonneg (M:ℝ)) (Nat.cast_nonneg d : 0≤(d:ℝ))]
    have hpre (t:ℕ) (ht:t≤M) : ‖∑ j∈range t,monoPhase (X/u) (0/u^2) M j‖≤E := by
      have hh := UpperPhase.upper_reciprocal_prefix M t (X/u) hM (div_pos hX hu) ht hsize
      simp only [monoPhase,zero_div,add_zero]
      simp only [neg_div] at hh
      apply hh.trans
      dsimp [E]
      rw [div_div_eq_mul_div]
      apply (div_le_div_iff_of_pos_right hX).mpr
      nlinarith only [mul_le_mul_of_nonneg_left huQ
        (show 0≤(1/2+Real.pi/8)*(6*(M:ℝ)^2) by positivity)]
    apply partial_weight _ _ _ _ (by dsimp [E]; positivity)
    intro t ht
    exact oscillating_subwindow _ t (l d) (e d) _ (fun s hs => hpre s (hs.trans ht))
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ d∈range Q,‖a d‖*(2*E*G) := by
      apply sum_le_sum; intro d hd
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hrow d (mem_range.mp hd)) (norm_nonneg _)
    _ = _ := by rw [←sum_mul]; dsimp [E,G]; ring

#print axioms tail_type_one_variation
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.PrimeSums
open ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

/-- One balanced Vaughan cutoff supplies the inner length in all supported
rectangles, even before any transposition. -/
theorem upper_support_geometry (U L R Q M : ℕ) (X T : ℝ)
    (hU : 0<U) (hL : 4*U^3≤L) (hx : 16*X≤(L:ℝ)*U) (hR : (R:ℝ)*T^2≤X)
    (hT : 2*T≤(U:ℝ)) :
    ((supported (smallMu U) ArithmeticFunction.log L R Q M ∨
      supported (smallCoeff U U) (zeta:ArithmeticFunction ℝ) L R Q M ∨
      supported (largeMu U) (largeCoeff U) L R Q M) →
      2*X≤(Q:ℝ)*(M:ℝ)^2 ∧ (Q:ℝ)*M*T^2≤X) ∧
    (supported (largeMu U) (largeCoeff U) L R Q M → T≤(Q:ℝ)) := by
  have small (hqm : L<4*(Q*M)) (hq : Q≤U*U) : U≤M := by
    by_contra! hm
    have hp := Nat.mul_le_mul hq hm.le
    nlinarith only [hp,hqm,hL]
  constructor
  · intro hs
    have hr : L<4*(Q*M) ∧ Q*M≤R := by
      rcases hs with h|h|h <;> exact supported_range h
    have hu : U≤2*M := by
      rcases hs with h|h|h
      · have hq := supported_small_mu h
        have hu' : U≤U*U := by simpa using Nat.mul_le_mul_left U hU
        have := small hr.1 (hq.trans hu'); omega
      · have := small hr.1 (supported_small_coeff h); omega
      · exact (supported_large h).2.le
    have hu' : (U:ℝ)≤2*M := by exact_mod_cast hu
    have hl' : (L:ℝ)≤4*((Q:ℝ)*M) := by exact_mod_cast hr.1.le
    have hm := mul_le_mul hl' hu' (Nat.cast_nonneg _) (by positivity)
    constructor
    · nlinarith only [hx,hm]
    · have hh : (Q:ℝ)*M≤R := by exact_mod_cast hr.2
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg T)).trans hR
  · intro hs
    have h : (U:ℝ)<2*Q := by exact_mod_cast (supported_large hs).1
    linarith

#print axioms upper_support_geometry
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction AsalSecim.ReciprocalKernel
open scoped ArithmeticFunction
noncomputable section

theorem upper_antitone (Q M : ℕ) (X : ℝ) (l e : ℕ→ℕ) (a : ℕ→ℂ) (f : ℕ→ℝ)
    (A : ℝ) (hQ : 0<Q) (hM : 0<M) (hX : 0<X) (hsmall : 2*X≤Q*(M:ℝ)^2)
    (ha : ∀ d∈range Q, ‖a d‖≤A/Q) (hf : 0≤f M) (hd : ∀ j<M,f (j+1)≤f j) :
    ‖∑ d∈range Q,a d*∑ j∈range M,(f j:ℂ)*bandWave X 0 Q M l e d j‖≤
    A*(24*(1/2+Real.pi/8)*(M:ℝ)^2*Q/X)*f 0 := by
  have H := tail_type_one_variation Q M X l e a (fun j => (f j:ℂ)) hQ hM hX hsmall
  rw [antitone_variation f M hf hd] at H
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hh := sum_le_sum (s:=range Q) ha
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  rw [show (Q:ℝ)*(A/Q)=A by field_simp] at hh
  have h0 : 0≤f 0 := by rw [←antitone_variation f M hf hd]; positivity
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) h0)

theorem upper_small_blocks (Q M L R U : ℕ) (X : ℝ)
    (hQ : 0<Q) (hM : 0<M) (hX : 0<X) (hsmall : 2*X≤Q*(M:ℝ)^2)
    (hexp : Real.exp 1 ≤ (M:ℝ)) :
    ‖freqBlock (smallMu U) ArithmeticFunction.log L R Q M X 0‖ ≤
        24*(1/2+Real.pi/8)*Real.log M*M*Q/X ∧
    ‖freqBlock (smallCoeff U U) (zeta:ArithmeticFunction ℝ) L R Q M X 0‖ ≤
        24*(1/2+Real.pi/8)*Real.log (2*(Q:ℝ))*M*Q/X := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hm1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hlog (j : ℕ) : invCoeff ArithmeticFunction.log M j =
      ((Real.log ((M:ℝ)+j)/((M:ℝ)+j):ℝ):ℂ) := by
    simp [invCoeff,ArithmeticFunction.log_apply]
  have hone (j : ℕ) : invCoeff (zeta:ArithmeticFunction ℝ) M j = ((((M:ℝ)+j)⁻¹:ℝ):ℂ) := by
    simp [invCoeff,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne (by omega : M+j≠0)]
  constructor
  · have hh := upper_antitone Q M X (firstRow L Q M) (firstRow R Q M) (invCoeff (smallMu U) Q)
      (fun j => Real.log ((M:ℝ)+j)/((M:ℝ)+j)) 1 hQ hM hX hsmall
      (fun d _ => invCoeff_bound _ Q d hQ 1 (truncated_abs U (Q+d)))
      (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)) (fun j _ => log_weight_decreases M hexp j)
    unfold freqBlock
    simp_rw [hlog]
    apply hh.trans_eq
    simp; field_simp <;> ring
  · have hh := upper_antitone Q M X (firstRow L Q M) (firstRow R Q M) (invCoeff (smallCoeff U U) Q)
      (fun j => ((M:ℝ)+j)⁻¹) (Real.log (2*(Q:ℝ))) hQ hM hX hsmall
      (by intro d hd
          apply invCoeff_bound _ Q d hQ
          apply (smallCoeff_bound U U (Q+d)).trans
          have hd' : (d:ℝ)≤Q := by exact_mod_cast (mem_range.mp hd).le
          apply Real.log_le_log (by positivity)
          push_cast; linarith) (by positivity)
      (by intro j _
          apply inv_anti₀ (by positivity)
          push_cast; linarith)
    unfold freqBlock
    simp_rw [hone]
    apply hh.trans_eq
    simp; field_simp <;> ring


#print axioms upper_small_blocks
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction AsalSecim.ReciprocalKernel
open scoped ArithmeticFunction
noncomputable section

set_option maxHeartbeats 900000 in
theorem upper_frequency_budget (L R U : ℕ) (X T : ℝ)
    (hU : 3≤U) (hRpos : 0<R) (hL : 4*U^3≤L) (hx : 16*X≤(L:ℝ)*U)
    (hR : (R:ℝ)*T^2≤X) (hT : 0<T) (htU : 2*T≤(U:ℝ)) :
    ‖freqWindow vonMangoldt L R X 0‖ ≤ 3*((dyadic R:ℝ)+1)^2*
      ((1+Real.log (2*(R:ℝ)))*
      (24*(1/2+Real.pi/8)*R/X+Real.sqrt ((4+8*(3+5*Real.pi))/T))) := by
  let C : ℝ := 24*(1/2+Real.pi/8)
  let W := 1+Real.log (2*(R:ℝ))
  let S := Real.sqrt ((4+8*(3+5*Real.pi))/T)
  have hr1 : (1:ℝ)≤R := by exact_mod_cast hRpos
  have hX : 0<X := (by positivity : 0<(R:ℝ)*T^2).trans_le hR
  have hC : 0<C := by dsimp [C]; positivity
  have hW : 0<W := by dsimp [W]; linarith [Real.log_nonneg (show 1≤2*(R:ℝ) by linarith)]
  have hS : 0≤S := Real.sqrt_nonneg _
  have hVL : U≤L := by
    have h := Nat.pow_le_pow_right (by omega : 0<U) (by decide : 1≤3)
    simp only [pow_one] at h; omega
  have small_bound (Q M : ℕ) (hq : 0<Q) (hm : 0<M) (hd : Q≤U*U)
      (hprod : L<4*(Q*M) ∧ Q*M≤R) (hsize : 2*X≤Q*(M:ℝ)^2) :
      ‖freqBlock (smallMu U) ArithmeticFunction.log L R Q M X 0‖≤W*(C*R/X+S) ∧
      ‖freqBlock (smallCoeff U U) (zeta:ArithmeticFunction ℝ) L R Q M X 0‖≤W*(C*R/X+S) := by
    have hlen : U≤M := by
      by_contra! H
      have hp := Nat.mul_le_mul hd H.le
      nlinarith only [hp,hprod.1,hL]
    have hM' : (0:ℝ)<M := by exact_mod_cast hm
    have hQ' : (0:ℝ)<Q := by exact_mod_cast hq
    have hM3 : (3:ℝ)≤M := by exact_mod_cast hU.trans hlen
    have Hb := upper_small_blocks Q M L R U X hq hm hX hsize (Real.exp_one_lt_three.le.trans hM3)
    have hP : (M:ℝ)*Q≤R := by exact_mod_cast (show M*Q≤R by simpa only [Nat.mul_comm M Q] using hprod.2)
    have hmR : M≤R := (show M≤Q*M by simpa using Nat.mul_le_mul_right M hq).trans hprod.2
    have hqR : Q≤R := (show Q≤Q*M by simpa using Nat.mul_le_mul_left Q hm).trans hprod.2
    have bound (w : ℝ) (hw : w≤W) : C*w*M*Q/X ≤ W*(C*R/X+S) := by
      calc
        _ = w*(C*((M:ℝ)*Q)/X) := by ring
        _ ≤ W*(C*(M*Q)/X) := mul_le_mul_of_nonneg_right hw (by positivity)
        _ ≤ W*(C*R/X+S) := by
          apply mul_le_mul_of_nonneg_left _ hW.le
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hC.le) hX.le).trans (le_add_of_nonneg_right hS)
    have hwM : Real.log (M:ℝ)≤W := by
      have hh : (M:ℝ)≤R := by exact_mod_cast hmR
      dsimp [W]; linarith [Real.log_le_log hM' (show (M:ℝ)≤2*R by linarith)]
    have hwQ : Real.log (2*(Q:ℝ))≤W := by
      have hh : (Q:ℝ)≤R := by exact_mod_cast hqR
      dsimp [W]; linarith [Real.log_le_log (by positivity : 0<2*(Q:ℝ)) (show 2*(Q:ℝ)≤2*R by linarith)]
    exact ⟨Hb.1.trans (bound _ hwM),Hb.2.trans (bound _ hwQ)⟩
  let geom := fun Q M => upper_support_geometry U L R Q M X T (by omega) hL hx hR htU
  have hnon : 0≤W*(C*R/X+S) := by positivity
  apply frequency_budget L R U U hVL X 0 (W*(C*R/X+S))
  · intro i hi j hj
    by_cases hs : supported (smallMu U) ArithmeticFunction.log L R (2^i) (2^j)
    · have hd := (supported_small_mu hs).trans (show U≤U*U by simpa using Nat.mul_le_mul_left U (show 1≤U by omega))
      exact (small_bound _ _ (by positivity) (by positivity) hd (supported_range hs) ((geom _ _).1 (Or.inl hs)).1).1
    · rw [empty_block _ _ _ _ _ _ _ _ (by positivity) hs,norm_zero]; exact hnon
  · intro i hi j hj
    by_cases hs : supported (smallCoeff U U) (zeta:ArithmeticFunction ℝ) L R (2^i) (2^j)
    · exact (small_bound _ _ (by positivity) (by positivity) (supported_small_coeff hs)
        (supported_range hs) ((geom _ _).1 (Or.inr (Or.inl hs))).1).2
    · rw [empty_block _ _ _ _ _ _ _ _ (by positivity) hs,norm_zero]; exact hnon
  · intro i hi j hj
    let Q := 2^i
    let M := 2^j
    have hq : 0<Q := by dsimp [Q]; positivity
    have hm : 0<M := by dsimp [M]; positivity
    change ‖freqBlock _ _ _ _ Q M _ _‖≤_
    by_cases hs : supported (largeMu U) (largeCoeff U) L R Q M
    · have h := (geom Q M).1 (Or.inr (Or.inr hs))
      have hz := tail_normalized M Q X T (firstRow L Q M) (firstRow R Q M)
        (invCoeff (largeMu U) Q) (invCoeff (largeCoeff U) M) 1 W hq hm hT ((geom Q M).2 hs) h.2 h.1
        zero_lt_one hW (fun d _ => invCoeff_bound _ Q d hq 1 (largeMu_control _ _).1) (by
          intro j hj
          apply invCoeff_bound _ M j hm
          obtain ⟨hp,hl,_⟩ := largeCoeff_control U (M+j)
          rw [abs_of_nonneg hp]
          have hmR : M≤R := (show M≤Q*M by simpa using Nat.mul_le_mul_right M hq).trans (supported_range hs).2
          have hlen : ((M+j:ℕ):ℝ)≤2*(R:ℝ) := by exact_mod_cast (show M+j≤2*R by have := mem_range.mp hj; omega)
          dsimp [W]; linarith [Real.log_le_log (by positivity : 0<((M+j:ℕ):ℝ)) hlen])
      apply (show ‖freqBlock _ _ _ _ Q M _ _‖≤W*S by simpa only [one_mul,freqBlock,S] using hz).trans
      apply mul_le_mul_of_nonneg_left _ hW.le
      exact le_add_of_nonneg_left (by positivity)
    · rw [empty_block _ _ _ _ _ _ _ _ hq hs,norm_zero]; exact hnon

#print axioms upper_frequency_budget
end
end AsalSecim.PrimeSums

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction
noncomputable section

/-- Both frequency signs and all subintervals share the same majorant. -/
theorem uniform_upper_frequency (L R U : ℕ) (T : ℝ) (hU : 3≤U) (hr : 0<R)
    (hL : 4*U^3≤L) (hT : 0<T) (htU : 2*T≤(U:ℝ)) (u v : ℕ)
    (hu : L≤u) (hv : v≤R) (X : ℝ) (hx : 16*|X|≤(L:ℝ)*U)
    (hR : (R:ℝ)*T^2≤|X|) :
    ‖freqWindow vonMangoldt u v X 0‖ ≤ 3*((dyadic R:ℝ)+1)^2*
      ((1+Real.log (2*(R:ℝ)))*(24*(1/2+Real.pi/8)/T^2+
         Real.sqrt ((4+8*(3+5*Real.pi))/T))) := by
  have hr1 : (1:ℝ)≤R := by exact_mod_cast hr
  have hw : 0≤1+Real.log (2*(R:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ)≤2*R by linarith)]
  by_cases order : u<v
  · have vp : 0<v := by omega
    have hv' : (v:ℝ)≤R := by exact_mod_cast hv
    have hu' : (L:ℝ)≤u := by exact_mod_cast hu
    have hf := (mul_le_mul_of_nonneg_right hv' (sq_nonneg T)).trans hR
    have hX : 0 < |X| := (show 0<(R:ℝ)*T^2 by positivity).trans_le hR
    have B := upper_frequency_budget u v U |X| T hU vp (hL.trans hu)
      (hx.trans (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg _))) hf hT htU
    have eqn : ‖freqWindow vonMangoldt u v X 0‖=‖freqWindow vonMangoldt u v |X| 0‖ := by
      by_cases pos : 0≤X
      · rw [abs_of_nonneg pos]
      · rw [abs_of_neg (lt_of_not_ge pos)]
        have eq := freq_neg u v X 0
        simp only [neg_zero] at eq
        rw [eq,RCLike.norm_conj]
    rw [eqn]; apply B.trans
    have logmono := Real.log_le_log (by positivity : 0<2*(v:ℝ)) (show 2*(v:ℝ)≤2*R by linarith)
    have dy : (dyadic v:ℝ)≤dyadic R := by exact_mod_cast Nat.log_mono_right (b:=2) hv
    have frac : 24*(1/2+Real.pi/8)*(v:ℝ)/|X|≤24*(1/2+Real.pi/8)/T^2 := by
      apply (div_le_div_iff₀ hX (sq_pos_of_pos hT)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hf (show (0:ℝ)≤24*(1/2+Real.pi/8) by positivity)]
    have hlogv : 0≤1+Real.log (2*(v:ℝ)) := by
      have h1 : (1:ℝ)≤v := by exact_mod_cast vp
      linarith [Real.log_nonneg (show (1:ℝ)≤2*v by linarith)]
    apply mul_le_mul _ _ (mul_nonneg hlogv (by positivity)) (by positivity)
    · gcongr
    · exact mul_le_mul (by linarith) (add_le_add frac le_rfl) (by positivity) hw
  · rw [freqWindow,Ioc_eq_empty (by omega),sum_empty,norm_zero]; positivity

#print axioms uniform_upper_frequency
end
end AsalSecim.PrimeSums
