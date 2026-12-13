module

public import StoppingPrime.PrimeFrequency

@[expose] public section

namespace AsalSecim.ReciprocalKernel
open Finset PhaseSum
noncomputable section

def squareScale (s : List ℕ) (M : ℝ) : ℝ :=
  (s.prod:ℝ)*(2:ℕ).ascFactorial s.length*M⁻¹^(s.length+2)

theorem square_leaf_bounds (s : List ℕ) (M N t : ℕ) (hM : 0< M)
    (hD : (M+t:ℕ)+(N:ℝ)+(s.sum:ℝ)≤4*M) :
    (4:ℝ)⁻¹^(s.length+2)*squareScale s M ≤ lowerKernel s [0,0] (M+t) N 0 ∧
    upperKernel s [0,0] (M+t) ≤ squareScale s M := by
  have hm : (0:ℝ)< M := by exact_mod_cast hM
  have hh : (M:ℝ)≤(M+t:ℕ) := by exact_mod_cast Nat.le_add_right M t
  have hx : (0:ℝ)<(M+t:ℕ)+(N:ℝ)+(s.sum:ℝ) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hm.trans_le hh) (Nat.cast_nonneg N)) (Nat.cast_nonneg _)
  simp only [lowerKernel,upperKernel,squareScale,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_mul]
  constructor
  · calc
      _ = ((s.prod:ℝ)*((2:ℕ).ascFactorial s.length:ℝ))*((4*(M:ℝ))⁻¹)^(s.length+2) := by
        rw [mul_inv_rev,mul_pow]; ring
      _ ≤ _ := by
        rw [show 2+s.length=s.length+2 by omega]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact inv_anti₀ hx hD
  · rw [show 2+s.length=s.length+2 by omega]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ hm hh

def squareRealScale (r : ℕ) (T M : ℝ) := T^r*((2:ℕ).ascFactorial (r+1):ℝ)*M⁻¹^(r+3)

theorem square_sharp (M N : ℕ) (s : List ℕ) (A lo : ℝ) (hM : 0< M) (hA : 0< A) (hlo : 0< lo)
    (hl : lo≤ A*lowerKernel (1::s) [0,0] M N 0)
    (hu : A*upperKernel (1::s) [0,0] M≤1/2) :
    ‖∑ j∈range N, diffWave (kernel [0,0]) (-A) s M j‖ ≤ (1/2+Real.pi/8)/lo := by
  let d := fun j:ℕ => A*difference (1::s) (kernel [0,0]) ((M:ℝ)+j)
  have hs (j : ℕ) : (M:ℝ)+(j+1:ℕ)=((M:ℝ)+j)+1 := by push_cast; ring
  apply first_difference_test (fun j => -A*difference s (kernel [0,0]) ((M:ℝ)+j)) d N lo hlo
  · intro j _
    simp only [hs,d,difference,Nat.cast_one]; ring
  · intro j _
    have hw := (difference_corridor (1::1::s) [0,0] 0 (by simp) ((M:ℝ)+j) (by positivity)).1
    have h₀ : 0≤ difference (1::1::s) (kernel [0,0]) ((M:ℝ)+j) := le_trans (by positivity) hw
    dsimp only [d]; rw [hs]; exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (by simpa only [difference, Nat.cast_one] using h₀)) hA.le
  · intro j hj
    have hw := window_kernel (1::s) [0,0] M N 0 j hM hj (by simp)
    exact ⟨hl.trans (mul_le_mul_of_nonneg_left hw.1 hA.le),(mul_le_mul_of_nonneg_left hw.2 hA.le).trans hu⟩

theorem square_explicit_test (N M H q r : ℕ) (A w : ℝ) (hA : 0< A) (hM : 0< M)
    (hN : N≤ M) (hH : 0< H) (hq : 0< q) (hw : 0≤ w) (hw1 : w≤1)
    (hgeom : r*H+1≤ M) (hshift : (H:ℝ)≤ M*w^(2^r)) (hnear : 2*(q:ℝ)≤ H*w^(2^r))
    (hupper : A*squareRealScale r H M≤1/2)
    (hsave : (1/2+Real.pi/8)/(A*(4:ℝ)⁻¹^(r+3)*squareRealScale r q M)≤ M*w^(2^r)) :
    ‖∑ j∈range N,wave (-A/((M:ℝ)+j)^2)‖≤5*M*w := by
  have hv := iterate_differences (kernel [0,0]) (-A) N H q hH hq ((M:ℝ)*w^(2^r)) (by positivity)
    r M [] (by
      intro s hs hss t ht
      obtain ⟨h1,h2,h3⟩ := list_shift_bounds s q H (fun h hh => ⟨(hss h hh).1,(hss h hh).2.le⟩)
      rw [hs] at h1 h2 h3
      have hD : (M+t:ℕ)+(N:ℝ)+((1::s).sum:ℝ)≤4*M := by
        exact_mod_cast (show M+t+N+(1::s).sum≤4*M by simp only [List.sum_cons]; omega)
      obtain ⟨hl,hu⟩ := square_leaf_bounds (1::s) M N t hM hD
      have hsc : squareRealScale r q M≤ squareScale (1::s) M ∧ squareScale (1::s) M≤ squareRealScale r H M := by
        simp only [squareRealScale,squareScale,List.length_cons,List.prod_cons,one_mul,hs]
        constructor
        · gcongr; exact_mod_cast h1
        · gcongr; exact_mod_cast h2
      simp only [List.length_cons,hs] at hl
      simp only [List.append_nil]
      apply (square_sharp (M+t) N s A (A*(4:ℝ)⁻¹^(r+3)*squareRealScale r q M) (by omega) hA
        (by unfold squareRealScale; positivity) _ _).trans hsave
      · calc
          _ ≤ (A*(4:ℝ)⁻¹^(r+3))*squareScale (1::s) M :=
            mul_le_mul_of_nonneg_left hsc.1 (by positivity)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hA.le
      · exact (mul_le_mul_of_nonneg_left (hu.trans hsc.2) hA.le).trans hupper)
  have hB := hv.trans (iteration_rate N H q M _ (by exact_mod_cast hN) hH (by positivity) r w hw hw1 hshift hnear le_rfl)
  convert hB using 2
  apply sum_congr rfl; intro j _
  unfold diffWave
  congr 1
  simp [kernel,difference,pow_two,div_eq_mul_inv]

#print axioms square_explicit_test
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology
noncomputable section
theorem squareScale_monotone (r : ℕ) {x y M : ℝ} (hx : 0≤ x) (hxy : x≤ y) (hM : 0≤ M) :
    squareRealScale r x M ≤ squareRealScale r y M := by unfold squareRealScale; gcongr
theorem square_floor_half {x : ℝ} (hx : 2≤ x) : x/2≤(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
/-- The shifts are rounded here, so neither an integral tuning parameter
nor a continuous bound on the integer rounding error is an extra input. -/
theorem square_shift_test (N M r : ℕ) (a w T : ℝ) (ha : 0< a) (hM : 0< M) (hN : N≤ M)
    (hw : 0< w) (hw1 : w≤1) (hT : 0< T) (hlarge : 8≤ T*w^(2^r))
    (hgeom : (r:ℝ)*T+1≤ M) (hshift : T≤ M*w^(2^r))
    (hupper : a*squareRealScale r T M≤1/2)
    (hsave : (1/2+Real.pi/8)/(a*(4:ℝ)⁻¹^(r+3)*squareRealScale r (T*w^(2^r)/8) M) ≤ M*w^(2^r)) :
    ‖∑ j ∈ range N, wave (-a/((M:ℝ)+j)^2)‖ ≤ 5*M*w := by
  let v := w^(2^r)
  have hv : 0< v := by dsimp [v]; positivity
  have hv1 : v≤1 := pow_le_one₀ hw.le hw1
  let H := ⌊T⌋₊
  let q := ⌊(H:ℝ)*v/2⌋₊
  have hTv : T*v≤ T := mul_le_of_le_one_right hT.le hv1
  have Hlo : T/2≤(H:ℝ) := square_floor_half (by dsimp [v] at hTv; linarith)
  have Hup : (H:ℝ)≤ T := Nat.floor_le hT.le
  have Hg : 0< H := by exact_mod_cast (by linarith : (0:ℝ)< H)
  have hAB : T*v/2≤(H:ℝ)*v := by linarith [mul_le_mul_of_nonneg_right Hlo hv.le]
  have hB : 2≤(H:ℝ)*v/2 := by change 8≤ T*v at hlarge; linarith
  have qlo : T*v/8≤(q:ℝ) := by
    have hh := square_floor_half hB
    change (H:ℝ)*v/2/2 ≤ (q:ℝ) at hh
    linarith
  have qup : (q:ℝ)≤(H:ℝ)*v/2 := Nat.floor_le (by positivity)
  have qg : 0< q := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0< T*v/8) qlo)
  apply square_explicit_test N M H q r a w ha hM hN Hg qg hw.le hw1 _ (Hup.trans hshift) _
  · apply le_trans _ hupper
    exact mul_le_mul_of_nonneg_left (squareScale_monotone r (Nat.cast_nonneg H) Hup (Nat.cast_nonneg M)) (by positivity)
  · apply le_trans _ hsave
    apply div_le_div_of_nonneg_left (by positivity) _ _
    · unfold squareRealScale; positivity
    · exact mul_le_mul_of_nonneg_left (squareScale_monotone r (by positivity) qlo (Nat.cast_nonneg M)) (by positivity)
  · exact_mod_cast (show (r:ℝ)*H+1 ≤ M by
      linarith [mul_le_mul_of_nonneg_left Hup (Nat.cast_nonneg r : (0:ℝ)≤ r)])
  · change 2*(q:ℝ) ≤ H*v
    linarith

theorem square_rescale (r : ℕ) (T v M : ℝ) :
    squareRealScale r (T*v/8) M=squareRealScale r T M*(v/8)^r := by
  rw [show T*v/8=T*(v/8) by ring]
  simp only [squareRealScale,mul_pow]; ring

/-- Choose the real shift by the intermediate value theorem; only the
range of the leading coefficient and the size of the perturbation matter. -/
theorem square_tuning_test (N M r : ℕ) (a w L U Z : ℝ) (ha : 0< a) (hM : 0< M) (hN : N≤ M)
    (hw : 0< w) (hw1 : w≤1) (hL : 0< L) (hLU : L≤ U)
    (hlarge : 8≤ L*w^(2^r)) (hgeom : (r:ℝ)*U+1≤ M) (hshift : U≤ M*w^(2^r))
    (hlo : a*squareRealScale r L M≤ Z) (hhi : Z≤ a*squareRealScale r U M) (hZ : Z≤1/2)
    (hsave : (1/2+Real.pi/8)/(Z*(4:ℝ)⁻¹^(r+3)*(w^(2^r)/8)^r) ≤ M*w^(2^r)) :
    ‖∑ j ∈ range N, wave (-a/((M:ℝ)+j)^2)‖ ≤ 5*M*w := by
  have hc : ContinuousOn (fun x:ℝ => a*squareRealScale r x M) (Set.Icc L U) := by
    unfold squareRealScale; fun_prop
  obtain ⟨T,⟨hLT,hTU⟩,hT⟩ := intermediate_value_Icc hLU hc (show Z ∈ Set.Icc _ _ from ⟨hlo,hhi⟩)
  change a*squareRealScale r T M=Z at hT
  apply square_shift_test N M r a w T ha hM hN hw hw1 (hL.trans_le hLT)
    (hlarge.trans (mul_le_mul_of_nonneg_right hLT (by positivity))) _ (hTU.trans hshift)
  · rwa [hT]
  · rwa [square_rescale,show a*(4:ℝ)⁻¹^(r+3)*(squareRealScale r T M*(w^(2^r)/8)^r) =
        (a*squareRealScale r T M)*(4:ℝ)⁻¹^(r+3)*(w^(2^r)/8)^r by ring,hT]
  · exact (add_le_add (mul_le_mul_of_nonneg_left hTU (Nat.cast_nonneg r)) le_rfl).trans hgeom

def smon (x c e : ℝ) := c*x^e

theorem sqmon_mul (x c d e f : ℝ) (hx : 0< x) :
    smon x c e*smon x d f=smon x (c*d) (e+f) := by
  simp only [smon,Real.rpow_add hx]; ring

theorem sqmon_pw (x c e : ℝ) (n : ℕ) (hx : 0< x) :
    (smon x c e)^n = smon x (c^n) (e*n) := by
  simp only [smon,mul_pow,Real.rpow_mul_natCast hx.le]

theorem sqmon_event (a b c d : ℝ) (hab : a< b) (hd : 0< d) :
    ∀ᶠ M : ℕ in atTop, smon M c a ≤ smon M d b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M:ℕ => (M:ℝ)) atTop atTop)
  filter_upwards [h.eventually (eventually_ge_atTop (c/d)),eventually_ge_atTop 1] with M hh hm
  have hx : (0:ℝ)< M := by exact_mod_cast (show 0< M by omega)
  change c/d ≤ (M:ℝ)^(b-a) at hh
  have hh' := (div_le_iff₀ hd).mp hh
  have hr : (M:ℝ)^b=(M:ℝ)^(b-a)*(M:ℝ)^a := by rw [←Real.rpow_add hx]; congr 1; ring
  simp only [smon,hr]; nlinarith [mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hx.le a)]

theorem sqmon_square_scale (x c e : ℝ) (r : ℕ) (hx : 0< x) :
    squareRealScale r (smon x c e) x =
      smon x (c^r*(2:ℕ).ascFactorial (r+1)) (e*r-(r+3)) := by
  rw [squareRealScale,sqmon_pw _ _ _ _ hx]
  simp only [smon]
  rw [show e*r-((r:ℝ)+3)=e*r+(-((r:ℝ)+3)) by ring,Real.rpow_add hx,Real.rpow_neg hx.le,
    show (r:ℝ)+3=((r+3:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,inv_pow]
  ring

/-- A power saving uniform in the length, the frequency scale, and the
sign of a smaller quadratic reciprocal perturbation. -/
theorem square_polynomial_window (r : ℕ) (δ κ : ℝ) (hκ : 0<κ) (hsmall : κ*(r+2)<1)
    (hgap : κ*(2*r+2)<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (N : ℕ) (a : ℝ), N≤ M →
      (M:ℝ)^(2+δ)≤ a → a≤(M:ℝ)^((r:ℝ)+2) →
      ‖∑ j ∈ range N, wave (-a/((M:ℝ)+j)^2)‖ ≤
        5*M*(M:ℝ)^(-κ/(2^r:ℕ)) := by
  let u : ℝ := 1/(2*((r:ℝ)+1))
  let R := κ*((r:ℝ)+2)-1
  have hu : 0< u := by dsimp [u]; positivity
  have hu1 : u≤1 := by dsimp [u]; apply (div_le_iff₀ (by positivity)).mpr; linarith [(Nat.cast_nonneg r : (0:ℝ)≤ r)]
  have hδ : 0<δ := lt_trans (by positivity) hgap
  have hg₁ : κ<1-κ := by nlinarith [mul_nonneg hκ.le (Nat.cast_nonneg r : (0:ℝ)≤ r)]
  have hg₂ : ((r:ℝ)+2)+(κ*r-(r+3))< R := by dsimp [R]; linarith
  have hg₃ : R<(2+δ)+((1-κ)*r-(r+3)) := by dsimp [R]; linarith
  have hg₄ : R<0 := by dsimp [R]; linarith
  have hrn : (0:ℝ)<(2^r:ℕ) := by positivity
  let C : ℝ := (4:ℝ)⁻¹^(r+3)*((1:ℝ)/8)^r
  have hC : 0< C := by dsimp [C]; positivity
  filter_upwards [eventually_ge_atTop 2,
    sqmon_event κ (1-κ) 8 u hg₁ hu,
    sqmon_event _ R (1*(8^r*((2:ℕ).ascFactorial (r+1):ℝ))) 1 hg₂ zero_lt_one,
    sqmon_event R _ 1 (1*(u^r*((2:ℕ).ascFactorial (r+1):ℝ))) hg₃ (by positivity),
    sqmon_event R 0 1 (1/2) hg₄ (by norm_num),
    sqmon_event 0 κ (1/2+Real.pi/8) C hκ hC] with M hM hLU hl hupp hZ hs
  intro N a hN ha haa
  let x := (M:ℝ)
  have hx2 : 2≤ x := by dsimp [x]; exact_mod_cast hM
  have hx : 0< x := by linarith
  have hw : 0< x^(-κ/(2^r:ℕ)) := Real.rpow_pos_of_pos hx _
  have hw1 : x^(-κ/(2^r:ℕ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hrn.le)
  have hv : (x^(-κ/(2^r:ℕ)))^(2^r:ℕ)=x^(-κ) := by
    rw [←Real.rpow_mul_natCast hx.le]; congr 1; field_simp
  have ha' : 0< a := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) ha
  have hxu : x*x^(-κ) = x^(1-κ) := by rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]
  have hxp : x^κ*x^(-κ)=1 := by rw [←Real.rpow_add hx]; simp
  apply square_tuning_test N M r a _ (smon x 8 κ) (smon x u (1-κ)) (smon x 1 R)
    ha' (by omega) hN hw hw1 (by dsimp [smon]; positivity) hLU
  · rw [hv]; dsimp only [smon]; linarith only [congrArg (fun y:ℝ => 8*y) hxp] <;> nlinarith [hxp]
  · have hl' : x^(1-κ)≤ x := by
      rw [←hxu]; exact mul_le_of_le_one_right hx.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    have hconst : (r:ℝ)*u≤1/2 := by
      dsimp [u]; rw [mul_one_div,div_le_iff₀ (by positivity)]
      linarith
    change (r:ℝ)*(u*x^(1-κ))+1≤ x
    nlinarith [mul_le_mul_of_nonneg_left hl' (mul_nonneg (Nat.cast_nonneg r) hu.le),
      mul_le_mul_of_nonneg_right hconst hx.le]
  · rw [hv]; change u*x^(1-κ)≤ x*x^(-κ); rw [hxu]; exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) hu1
  · apply (mul_le_mul_of_nonneg_right haa (by unfold squareRealScale smon; positivity)).trans
    rw [sqmon_square_scale _ _ _ _ hx]
    rw [←sqmon_mul _ _ _ _ _ hx] at hl
    simpa only [smon,one_mul] using hl
  · apply hupp.trans _
    rw [←sqmon_mul _ _ _ _ _ hx,←sqmon_square_scale _ _ _ _ hx]
    apply mul_le_mul_of_nonneg_right _ (by unfold squareRealScale smon; positivity)
    simpa [smon] using ha
  · simpa [smon] using hZ
  · rw [hv]; change (1/2+Real.pi/8)/(_*_*_) ≤ x*x^(-κ)
    apply (div_le_iff₀ (by dsimp [smon]; positivity)).mpr
    have he : x*x^(-κ)*(smon x 1 R*(4:ℝ)⁻¹^(r+3)*(x^(-κ)/8)^r) = smon x C κ := by
      rw [hxu,div_pow,←Real.rpow_mul_natCast hx.le]
      simp only [smon,one_mul,C]
      have hp : x^(1-κ)*x^R*x^(-κ*(r:ℝ))=x^κ := by
        rw [←Real.rpow_add hx,←Real.rpow_add hx]; congr 1; dsimp [R]; ring
      rw [←hp]; ring_nf <;> norm_num
    rw [he]; simpa [smon] using hs


#print axioms square_polynomial_window
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.ReciprocalKernel
open Filter Finset PhaseSum
open scoped Topology ComplexConjugate
noncomputable section

theorem square_parameter_size (n P : ℕ) (δ a : ℝ) (hn : 1≤ n) (hδ : 0<δ) (hd : δ≤1/4)
    (hP : (n:ℝ)^(1/4:ℝ)≤ P) (hS : (P:ℝ)≤(n:ℝ)^(1/2-δ))
    (ha : (n:ℝ)≤ a) (hA : a≤(n:ℝ)^(101/100:ℝ)) :
    (P:ℝ)^(2+δ)≤ a ∧ a≤(P:ℝ)^(5:ℝ) := by
  have h1 : (1:ℝ)≤ n := by exact_mod_cast hn
  constructor
  · apply le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hS (by positivity)) _
    rw [←Real.rpow_mul (Nat.cast_nonneg n)]
    have hpow : (1/2-δ)*(2+δ)≤1 := by nlinarith [sq_nonneg δ]
    exact ((Real.rpow_le_rpow_of_exponent_le h1 hpow).trans_eq (Real.rpow_one _)).trans ha
  · apply hA.trans
    have h₁ := Real.rpow_le_rpow_of_exponent_le h1 (show (101/100:ℝ)≤(1/4)*5 by norm_num)
    rw [Real.rpow_mul (Nat.cast_nonneg n)] at h₁
    exact h₁.trans (Real.rpow_le_rpow (by positivity) hP (by norm_num))

theorem signed_square_prefix (P N : ℕ) (a B : ℝ)
    (h : ‖∑ j∈range N,wave (-|a|/((P:ℝ)+j)^2)‖≤ B) :
    ‖∑ j∈range N,wave (a/((P:ℝ)+j)^2)‖≤ B := by
  by_cases ha : a≤0
  · simpa [abs_of_nonpos ha] using h
  · rw [abs_of_nonneg (le_of_not_ge ha)] at h
    have he : (∑ j∈range N,wave (a/((P:ℝ)+j)^2)) =
        conj (∑ j∈range N,wave (-a/((P:ℝ)+j)^2)) := by
      rw [map_sum]
      apply sum_congr rfl; intro j hj
      rw [wave_conj]; congr 1; ring
    rwa [he,Complex.norm_conj]

theorem square_paper_prefix (δ : ℝ) (hδ : 0<δ) (hd : δ≤1/4) :
    ∃ c : ℝ, 0< c ∧ ∀ᶠ n:ℕ in atTop, ∀ (P N : ℕ) (a : ℝ),
      (n:ℝ)^(1/4:ℝ)≤ P → (P:ℝ)≤(n:ℝ)^(1/2-δ) → N≤ P →
      (n:ℝ)≤|a| → |a|≤(n:ℝ)^(101/100:ℝ) →
      ‖∑ j∈range N,wave (a/((P:ℝ)+j)^2)‖≤5*P*(n:ℝ)^(-c) := by
  let κ := δ/16
  have hk : 0<κ := by dsimp [κ]; positivity
  have hp := square_polynomial_window 3 δ κ hk (by dsimp [κ]; norm_num; linarith)
    (by dsimp [κ]; norm_num; linarith)
  obtain ⟨M,H⟩ := eventually_atTop.1 hp
  let c := κ/32
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  have hnat := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hnat.eventually (eventually_ge_atTop (M:ℝ)),eventually_ge_atTop 1] with n hh hn
  intro P N a hP hS hN ha hA
  change (M:ℝ)≤(n:ℝ)^(1/4:ℝ) at hh
  have hPM : M≤ P := by exact_mod_cast hh.trans hP
  obtain ⟨hlo,hup⟩ := square_parameter_size n P δ |a| hn hδ hd hP hS ha hA
  have hb := H P hPM N |a| hN hlo (by norm_num at *; exact hup)
  apply (signed_square_prefix P N a _ hb).trans
  have hnpos : 0<(n:ℝ) := by exact_mod_cast hn
  have hh' := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnpos (1/4:ℝ)) hP
    (show -κ/(2^3:ℕ)≤(0:ℝ) by norm_num; linarith)
  rw [←Real.rpow_mul hnpos.le] at hh'
  convert mul_le_mul_of_nonneg_left hh' (by positivity : 0≤5*(P:ℝ)) using 1 <;> dsimp [c] <;> congr 2 <;> norm_num <;> ring

#print axioms square_paper_prefix
end
end AsalSecim.ReciprocalKernel

namespace AsalSecim.SquareBoundary
open Finset AsalSecim.PhaseSum
noncomputable section

def cosCoeff (m j : ℕ) : ℝ := ((2*m).choose j:ℝ)/4^m

theorem cosCoeff_sum (m : ℕ) :
    ∑ j∈range (2*m+1), cosCoeff m j=1 := by
  simp only [cosCoeff,←sum_div]
  have he : (∑ j∈range (2*m+1), ((2*m).choose j:ℝ))=(2:ℝ)^(2*m) := by
    exact_mod_cast Nat.sum_range_choose (2*m)
  rw [he,pow_mul]; norm_num

theorem cos_expansion (m : ℕ) (x : ℝ) :
    ((Real.cos (2*Real.pi*x)^2)^m:ℂ) =
    ∑ j∈range (2*m+1), (cosCoeff m j:ℂ)*wave ((2*(j:ℝ)-2*m)*x) := by
  have hcos : ((Real.cos (2*Real.pi*x):ℝ):ℂ)=(wave x+wave (-x))/2 := by
    unfold wave
    rw [show 2*Real.pi*(-x)=-(2*Real.pi*x) by ring,Complex.ofReal_neg]
    rw [mul_comm Complex.I,Complex.exp_mul_I]
    rw [mul_comm Complex.I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
    ring
  have hpow (t : ℝ) (s : ℕ) : (wave t)^s=wave (s*t) := by
    induction s with
    | zero => simp [wave]
    | succ s ih => rw [pow_succ,ih,←wave_add]; congr 1; push_cast; ring
  change ((Real.cos (2*Real.pi*x):ℂ)^2)^m=_
  rw [hcos,←pow_mul,div_pow,add_pow,sum_div]
  apply sum_congr rfl; intro j hj
  have hh : j≤2*m := by simpa using hj
  rw [hpow,hpow,←wave_add]
  have he : (j:ℝ)*x+((2*m-j:ℕ):ℝ)*(-x) = (2*(j:ℝ)-2*m)*x := by
    rw [Nat.cast_sub hh]; push_cast; ring
  rw [he]
  unfold cosCoeff; push_cast
  rw [pow_mul]; norm_num; ring

theorem center_square_bound (m : ℕ) :
    (m+1:ℝ)*(cosCoeff m m)^2≤1 := by
  induction m with
  | zero => norm_num [cosCoeff]
  | succ m ih =>
    have hc : cosCoeff (m+1) (m+1) = cosCoeff m m*((2*(m:ℝ)+1)/(2*(m+1))) := by
      have h := Nat.succ_mul_centralBinom_succ m
      change (m+1)*(2*(m+1)).choose (m+1) = 2*(2*m+1)*(2*m).choose m at h
      have hh : ((m:ℝ)+1)*((2*(m+1)).choose (m+1):ℝ)=2*(2*m+1)*((2*m).choose m:ℝ) := by exact_mod_cast h
      unfold cosCoeff; rw [pow_succ]; field_simp; nlinarith only [hh]
    rw [hc,Nat.cast_add_one]
    have hpos : 0<(m:ℝ)+1 := by positivity
    have hfac : ((m:ℝ)+2)*(2*m+1)^2 ≤ (m+1)*(2*(m+1))^2 := by
      nlinarith [(Nat.cast_nonneg m : (0:ℝ)≤ m)]
    have ha : ((m:ℝ)+2)*((2*m+1)/(2*(m+1)))^2 ≤ m+1 := by
      rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
      exact hfac
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (cosCoeff m m)),ih]

#print axioms cos_expansion
#print axioms center_square_bound
end
end AsalSecim.SquareBoundary

namespace AsalSecim.SquareBoundary
open Finset AsalSecim.PhaseSum
noncomputable section

set_option maxHeartbeats 1600000 in
theorem envelope_mean (m : ℕ) (s : Finset ℕ) (y : ℕ→ℝ) (E : ℝ) (hE : 0≤ E)
    (hb : ∀ j∈range (2*m+1), j≠m → ‖∑ d∈s, wave ((2*(j:ℝ)-2*m)*y d)‖≤ E) :
    ∑ d∈s,(Real.cos (2*Real.pi*y d)^2)^m ≤ (s.card:ℝ)/Real.sqrt (m+1)+E := by
  let S := range (2*m+1)
  let C := cosCoeff m
  have hC (j : ℕ) : 0≤ C j := by dsimp [C,cosCoeff]; positivity
  have he : ((∑ d∈s,(Real.cos (2*Real.pi*y d)^2)^m:ℝ):ℂ) =
      ∑ j∈S, (C j:ℂ)*∑ d∈s, wave ((2*(j:ℝ)-2*m)*y d) := by
    rw [Complex.ofReal_sum]
    trans ∑ d∈s, ∑ j∈S,(C j:ℂ)*wave ((2*(j:ℝ)-2*m)*y d)
    · apply sum_congr rfl
      intro d hd
      simpa only [Complex.ofReal_pow, S, C] using cos_expansion m (y d)
    · rw [sum_comm]
      simp_rw [mul_sum]
  have hh := congrArg (fun z:ℂ => ‖z‖) he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun d hd => by positivity))] at hh
  have hm : m ∈ S := mem_range.mpr (by omega)
  have hcs : ∑ j∈S,C j=1 := cosCoeff_sum m
  have hzero : ∑ d∈s, wave ((2*(m:ℝ)-2*m)*y d)=(s.card:ℂ) := by simp [wave]
  have hE' : ‖∑ j∈S.erase m,(C j:ℂ)*∑ d∈s,wave ((2*(j:ℝ)-2*m)*y d)‖≤ E := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ j∈S.erase m,C j*E := by
        apply sum_le_sum; intro j hj
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hC j)]
        exact mul_le_mul_of_nonneg_left (hb _ (mem_of_mem_erase hj) (ne_of_mem_erase hj)) (hC j)
      _ ≤ (∑ j∈S,C j)*E := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (erase_subset m _) (fun j _ _ => hC j)) hE
      _ = _ := by rw [hcs,one_mul]
  have hcent : C m ≤ 1/Real.sqrt (m+1) := by
    have hs := center_square_bound m
    have hr := Real.sq_sqrt (by positivity : (0:ℝ)≤ m+1)
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
    apply le_of_sq_le_sq _ zero_le_one
    have he : (C m*Real.sqrt (m+1))^2 = ((m:ℝ)+1)*(C m)^2 := by rw [mul_pow,hr]; ring
    rw [he,one_pow]
    exact hs
  rw [hh,←sum_erase_add S _ hm,hzero]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hC _),Complex.norm_natCast]
  rw [add_comm]
  apply add_le_add _ hE'
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_right hcent (Nat.cast_nonneg s.card : (0:ℝ)≤ s.card)

#print axioms envelope_mean
end
end AsalSecim.SquareBoundary
