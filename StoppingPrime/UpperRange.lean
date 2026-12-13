module

public import StoppingPrime.PrimeFrequency

@[expose] public section

namespace AsalSecim
open Finset
noncomputable section

/-- Uniform relative error for theta at the two endpoints gives an additive
normalized block error, independent of the block index. -/
theorem upper_head_point (n j : ℕ) (hn : 0< n) (e : ℝ) (he : 0≤ e)
    (h : ∀ d∈({2*j+1,2*j+2}:Finset ℕ),
      |Chebyshev.theta ((n:ℝ)/d)-(n:ℝ)/d| ≤ e*((n:ℝ)/d)) :
    |oddBlock n j - 1/(2*((j:ℝ)+1))|≤2*e := by
  let m := ((2*j+1:ℕ):ℝ)
  let x := (n:ℝ)/m
  let y := (n:ℝ)/(m+1)
  have hp : (0:ℝ)< n := by exact_mod_cast hn
  have hm : 0< m := by dsimp [m]; positivity
  have ha : |Chebyshev.theta x-x|≤ e*x := h _ (mem_insert_self ..)
  have hb : |Chebyshev.theta y-y|≤ e*y := by
    have := h (2*j+2) (by simp)
    simpa only [y,m,Nat.cast_add_one,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,add_assoc,one_add_one_eq_two] using this
  have hxy : y≤ x := div_le_div_of_nonneg_left hp.le hm (by linarith)
  have hmain : m*(x-y)/n=1/(2*((j:ℝ)+1)) := by
    dsimp [x,y,m]; push_cast; field_simp <;> ring
  have hod : oddBlock n j=m*(Chebyshev.theta x-Chebyshev.theta y)/n := by
    rw [oddBlock_prime_log,blockPrimeLog_eq_theta _ _ (by omega)]
  have heq : oddBlock n j-1/(2*((j:ℝ)+1)) =
      (m/n)*((Chebyshev.theta x-x)-(Chebyshev.theta y-y)) := by rw [hod,←hmain]; ring
  rw [heq,abs_mul,abs_of_nonneg (div_nonneg hm.le hp.le)]
  calc
    _ ≤ (m/n)*(e*x+e*y) := mul_le_mul_of_nonneg_left ((by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Chebyshev.theta x-x) (-(Chebyshev.theta y-y)) : |(Chebyshev.theta x-x)-(Chebyshev.theta y-y)|≤|Chebyshev.theta x-x|+|Chebyshev.theta y-y|).trans (add_le_add ha hb)) (div_nonneg hm.le hp.le)
    _ ≤ (m/n)*(e*x+e*x) := by gcongr
    _ = _ := by dsimp [x]; field_simp; ring

theorem upper_head_total (n K : ℕ) (hn : 0< n) (e : ℝ) (he : 0≤ e)
    (h : ∀ d:ℕ, 0< d → d≤2*K →
      |Chebyshev.theta ((n:ℝ)/d)-(n:ℝ)/d|≤ e*((n:ℝ)/d)) :
    |(∑ j∈range K,oddBlock n j)-(harmonic K:ℝ)/2|≤2*K*e := by
  have hid : (harmonic K:ℝ)/2=∑ j∈range K,1/(2*((j:ℝ)+1)) := (sum_unitWeight K).symm
  rw [hid,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j∈range K,2*e := by
      apply sum_le_sum; intro j hj
      apply upper_head_point _ _ hn e he
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      have hj' := mem_range.mp hj
      exact h d (by omega) (by omega)
    _ = _ := by simp; ring

#print axioms upper_head_total
end
end AsalSecim

namespace AsalSecim.UpperPhase
open Finset PhaseSum
noncomputable section

theorem upper_reciprocal_prefix (P N : ℕ) (a : ℝ) (hP : 0< P) (ha : 0< a) (hN : N≤ P)
    (hsize : a≤(P:ℝ)^2/2) :
    ‖∑ j∈range N,wave (-a/((P:ℝ)+j))‖ ≤ (1/2+Real.pi/8)*(6*(P:ℝ)^2)/a := by
  let d := fun j:ℕ => a/(((P:ℝ)+j)*((P:ℝ)+j+1))
  have hpr : (0:ℝ)< P := by exact_mod_cast hP
  have hp1 : (1:ℝ)≤ P := by exact_mod_cast hP
  have hD (j:ℕ) : 0<(P:ℝ)+j := by positivity
  have hden (j:ℕ) : 0<((P:ℝ)+j)*((P:ℝ)+j+1) := by positivity
  let ρ := a/(6*(P:ℝ)^2)
  have hr : 0<ρ := by dsimp [ρ]; positivity
  have hz := first_difference_test (fun j:ℕ => -a/((P:ℝ)+j)) d N ρ hr (by
    intro j hj
    dsimp [d]; push_cast
    field_simp [(hD j).ne', (show (P:ℝ)+j+1≠0 by positivity)] <;> ring) (by
    intro j hj; dsimp [d]; push_cast
    apply div_le_div_of_nonneg_left ha.le (hden _) _
    gcongr <;> linarith) (by
    intro j hj
    have hj' : (j:ℝ)≤ P := by exact_mod_cast hj.trans hN
    have hbig : ((P:ℝ)+j)*((P:ℝ)+j+1)≤6*(P:ℝ)^2 := by
      have h₁ : (P:ℝ)+j≤2*P := by linarith
      have h₂ : (P:ℝ)+j+1≤3*P := by linarith
      nlinarith only [mul_le_mul h₁ h₂ (by positivity) (by positivity)]
    have hsmall : (P:ℝ)^2≤((P:ℝ)+j)*((P:ℝ)+j+1) := by
      rw [sq]; apply mul_le_mul <;> first | positivity | linarith [(Nat.cast_nonneg j : (0:ℝ)≤ j)]
    exact ⟨div_le_div_of_nonneg_left ha.le (hden _) hbig,
      (div_le_iff₀ (hden _)).mpr (by linarith)⟩)
  apply hz.trans_eq
  dsimp [ρ]; field_simp

#print axioms upper_reciprocal_prefix
end
end AsalSecim.UpperPhase
namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology ComplexConjugate
noncomputable section

theorem upper_bilinear (M Q q : ℕ) (X : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ)
    (hQ : 0< Q) (hM : 0< M) (hq : 0< q) (hX : 0< X)
    (hsmall : 2*X≤ Q*(M:ℝ)^2)
    (ha : ∀ d∈range Q, ‖a d‖≤1) (hb : ∀ j∈range M, ‖b j‖≤1) :
    ‖∑ j∈range M, b j*∑ d∈range Q, a d*bandWave X 0 Q M l e d j‖^2 ≤
      (M:ℝ)*Q*(2*q*M+Q*(8*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q))) := by
  let B := 8*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q)
  let z := bandWave X 0 Q M l e
  let corr := fun d k => ‖∑ j∈range M, z d j*conj (z k j)‖
  have hQ' : (0:ℝ)< Q := by exact_mod_cast hQ
  have hq' : (0:ℝ)< q := by exact_mod_cast hq
  have hB : 0≤ B := by dsimp [B]; positivity
  have hz (d j : ℕ) : ‖z d j‖≤1 := by
    unfold z bandWave
    split <;> simp [monoPhase,wave_norm]
  have hnear (d k : ℕ) : corr d k≤ M := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j∈range M,(1:ℝ) := by
        apply sum_le_sum; intro j hj
        rw [norm_mul,RCLike.norm_conj]
        simpa using mul_le_mul (hz d j) (hz k j) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  have hfar (d k : ℕ) (hd : d< Q) (hk : k< Q) (hg : d+q≤ k) : corr d k≤ B := by
    let f := fun j => rectWave X Q M d j*conj (rectWave X Q M k j)
    have hpre (t:ℕ) (ht:t≤ M) : ‖∑ j∈range t, f j‖ ≤ 4*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q) :=
      far_pair X hX Q M q t hQ hM hq ht hsmall hd hk (Or.inl hg)
    have one (i j : ℕ) : monoPhase (X/((Q:ℝ)+i)) (0/((Q:ℝ)+i)^2) M j = rectWave X Q M i j := by
      unfold monoPhase rectWave; congr 1; simp only [zero_div,add_zero,div_div,neg_div]
    have eqn (j : ℕ) : z d j*conj (z k j) =
        if max (l d) (l k)≤ j ∧ j< min (e d) (e k) then f j else 0 := by
      dsimp only [z,bandWave]; rw [one,one]
      by_cases h₁ : l d≤ j ∧ j< e d <;> by_cases h₂ : l k≤ j ∧ j< e k
      · simp only [if_pos h₁,if_pos h₂,if_pos (by omega : max (l d) (l k)≤ j ∧ j< min (e d) (e k)),f]
      all_goals simp [h₁,h₂,show ¬(max (l d) (l k)≤ j ∧ j< min (e d) (e k)) by omega] <;> intros <;> omega
    unfold corr; simp_rw [eqn]
    apply (oscillating_subwindow _ _ _ _ _ hpre).trans_eq
    dsimp [B]; ring
  have hrow (d : ℕ) (hd : d∈range Q) :
      ∑ k∈range Q, ‖a d‖*‖a k‖*corr d k ≤ (2*q:ℝ)*M+Q*B := by
    calc
      _ ≤ ∑ k∈range Q, ((if d< k+q ∧ k< d+q then (M:ℝ) else 0)+B) := by
        apply sum_le_sum; intro k hk
        have hcoef : ‖a d‖*‖a k‖ ≤ 1 := by simpa using mul_le_mul (ha d hd) (ha k hk) (norm_nonneg _) zero_le_one
        apply (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans
        split_ifs with hp
        · linarith [hnear d k]
        · rw [zero_add]
          rcases (by omega : d+q≤ k ∨ k+q≤ d) with hh|hh
          · exact hfar d k (mem_range.mp hd) (mem_range.mp hk) hh
          · change ‖∑ j∈range M,z d j*conj (z k j)‖≤ B
            rw [swap_correlation]
            exact hfar k d (mem_range.mp hk) (mem_range.mp hd) hh
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_filter]
        simp only [sum_const,nsmul_eq_mul,card_range]
        have hc : ((range Q).filter (fun k => d< k+q ∧ k< d+q)).card ≤ 2*q := by
          calc
            _ ≤ (Ico (d+1-q) (d+q)).card := by
              apply card_le_card; intro k hk
              have hh := (mem_filter.mp hk).2
              exact mem_Ico.mpr ⟨by omega,hh.2⟩
            _ ≤ _ := by rw [Nat.card_Ico]; omega
        gcongr; exact_mod_cast hc
  have hsum := sum_le_sum (s:=range Q) hrow
  simp only [sum_const,nsmul_eq_mul,card_range] at hsum
  have hbs : ∑ j ∈ range M, ‖b j‖^2 ≤ M := by
    calc
      _ ≤ ∑ _j ∈ range M, (1:ℝ) := sum_le_sum (fun j hj => pow_le_one₀ (norm_nonneg _) (hb _ hj))
      _ = _ := by simp
  apply (bilinear_correlation (range M) (range Q) a b z).trans
  rw [mul_assoc (M:ℝ)]
  exact mul_le_mul hbs hsum (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))) (Nat.cast_nonneg _)

#print axioms upper_bilinear
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

theorem upper_bilinear_gain (M Q : ℕ) (X T : ℝ) (l e : ℕ→ℕ) (a b : ℕ→ℂ)
    (hQ : 0< Q) (hM : 0< M) (hT : 1≤ T) (hsize : T^2≤ Q)
    (hl : (Q:ℝ)*M*T^4≤ X) (hu : 2*X≤ Q*(M:ℝ)^2)
    (ha : ∀ d∈range Q, ‖a d‖≤1) (hb : ∀ j∈range M, ‖b j‖≤1) :
    ‖∑ j∈range M, b j*∑ d∈range Q, a d*bandWave X 0 Q M l e d j‖≤16*Q*M/T := by
  have ht := zero_lt_one.trans_le hT
  have hq : (0:ℝ)< Q := by exact_mod_cast hQ
  have hm : (0:ℝ)< M := by exact_mod_cast hM
  have hx := (by positivity : 0<(Q:ℝ)*M*T^4).trans_le hl
  let q := ⌈(Q:ℝ)/T^2⌉₊
  have hqlo : (Q:ℝ)/T^2≤ q := Nat.le_ceil _
  have hqhi : (q:ℝ)≤2*Q/T^2 := by
    have h₁ := Nat.ceil_lt_add_one (show 0≤(Q:ℝ)/T^2 by positivity)
    change (q:ℝ)<(Q:ℝ)/T^2+1 at h₁
    have h₂ := (one_le_div (by positivity : 0< T^2)).mpr hsize
    linarith only [h₁,h₂,show 2*(Q:ℝ)/T^2=2*((Q:ℝ)/T^2) by ring]
  have hqpos : (0:ℝ)< q := (by positivity : 0<(Q:ℝ)/T^2).trans_le hqlo
  have H := upper_bilinear M Q q X l e a b hQ hM (by exact_mod_cast hqpos) hx hu ha hb
  have hden : (Q:ℝ)^2*M*T^2≤ X*q := by
    apply le_trans _ (mul_le_mul hl hqlo (by positivity) hx.le)
    field_simp; ring_nf; exact le_rfl
  have hB : 8*(3+5*Real.pi)*(M:ℝ)^2*Q^2/(X*q)≤184*M/T^2 := by
    apply (div_le_iff₀ (mul_pos hx hqpos)).mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hpi := Real.pi_lt_four.le
    nlinarith only [mul_le_mul_of_nonneg_left hden (by positivity : 0≤184*(M:ℝ)),
      mul_le_mul_of_nonneg_right hpi (by positivity : 0≤40*(M:ℝ)^2*Q^2*T^2)]
  apply le_of_sq_le_sq _ (by positivity)
  apply H.trans
  calc
    _ ≤ (M:ℝ)*Q*(2*(2*Q/T^2)*M+Q*(184*M/T^2)) := by gcongr
    _ ≤ _ := by field_simp; nlinarith [sq_nonneg ((M:ℝ)*Q)]

#print axioms upper_bilinear_gain
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.PrimeSums
open Finset ArithmeticFunction ReciprocalKernel
noncomputable section

theorem phase_on_product (Q M d j L R : ℕ) (X Y : ℝ) (hQ : 0<Q) :
    bandWave X Y Q M (firstRow L Q M) (firstRow R Q M) d j =
    if L<(Q+d)*(M+j) ∧ (Q+d)*(M+j)≤R then phaseAt X Y ((Q+d)*(M+j)) else 0 := by
  unfold bandWave firstRow
  by_cases h : L<(Q+d)*(M+j) ∧ (Q+d)*(M+j)≤R
  · simp only [if_pos h,if_pos ((product_slice L R Q M d j hQ).mp h),phase_factored]
  · simp only [if_neg h,if_neg (mt (product_slice L R Q M d j hQ).mpr h)]

theorem transpose_block (A B : ArithmeticFunction ℝ) (L R Q M : ℕ) (X Y : ℝ)
    (hQ : 0<Q) (hM : 0<M) :
    freqBlock A B L R Q M X Y = freqBlock B A L R M Q X Y := by
  unfold freqBlock
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j hj
  apply sum_congr rfl; intro d hd
  rw [phase_on_product _ _ _ _ _ _ _ _ hQ,phase_on_product _ _ _ _ _ _ _ _ hM,Nat.mul_comm (Q+d)]
  ring

#print axioms transpose_block
end
end AsalSecim.PrimeSums


namespace AsalSecim.UpperPhase
open Filter
noncomputable section

/-- In a dyadic product window a reciprocal phase is in the first difference
range whenever the inner variable is the longer one and the phase frequency is small. -/
theorem upper_long_side {n Q M : ℕ} {X : ℝ} (hn : 1≤n) (hQM : Q≤M)
    (hprod : (n:ℝ)^(4/5:ℝ)≤(Q:ℝ)*M) (hX : 2*X≤(n:ℝ)^(11/10:ℝ)) :
    2*X≤(Q:ℝ)*M^2 := by
  have hx : (0:ℝ)<n := by exact_mod_cast hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hr : (Q:ℝ)≤M := by exact_mod_cast hQM
  have hp : (n:ℝ)^(2/5:ℝ)≤M := by
    have he : ((n:ℝ)^(2/5:ℝ))^2=(n:ℝ)^(4/5:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]; norm_num
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [he,sq]; exact hprod.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  have hh := mul_le_mul hprod hp (Real.rpow_nonneg hx.le _) (by positivity)
  rw [←Real.rpow_add hx] at hh
  apply hX.trans
  calc
    _ ≤ (n:ℝ)^((4/5:ℝ)+2/5) := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
    _ ≤ _ := by simpa only [sq,mul_assoc] using hh

#print axioms upper_long_side
end
end AsalSecim.UpperPhase