module

@[expose] public section

/-!
# Faktöriyel ve Pell dizisi

Sıra k = j+1. Önceki dosyanın fact, Solution, pairAt, termAt
tanımları ve büyüme kanıtı aynen korunmuştur. İkinci katsayı U
aşağıda uAt ile gösteriliyor.
-/
namespace Brocard
def fact : Nat → Nat
  | 0 => 1
  | j + 1 => fact j * (j + 1)

def Solution (n m : Nat) : Prop := fact n + 1 = m * m


def pairAt (x A : Nat) : Nat → Nat × Nat
  | 0 => (x, 1)
  | j + 1 =>
    let p := pairAt x A j
    (p.1 * x + A * p.2, p.1 + x * p.2)

def termAt (x A j : Nat) : Nat := (pairAt x A j).1

theorem pellGrowth (x A : Nat) (hx : x * x = A + 1) (j : Nat) :
    A ^ (j + 1) + 1 ≤ termAt x A j * termAt x A j := by
  induction j with
  | zero =>
    change A ^ 1 + 1 ≤ x * x
    exact Nat.le_of_eq (by rw [Nat.pow_one, hx])
  | succ j ih =>
    have hstep : termAt x A j * x ≤ termAt x A (j + 1) := by
      change termAt x A j * x ≤ termAt x A j * x + A * (pairAt x A j).2
      omega
    calc
      A ^ ((j + 1) + 1) + 1 = A ^ (j + 1) * A + 1 := by rw [Nat.pow_succ]
      _ ≤ (A ^ (j + 1) + 1) * (A + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      _ ≤ (termAt x A j * termAt x A j) * (x * x) :=
        Nat.mul_le_mul ih (Nat.le_of_eq hx.symm)
      _ = (termAt x A j * x) * (termAt x A j * x) := by ac_rfl
      _ ≤ termAt x A (j + 1) * termAt x A (j + 1) := Nat.mul_le_mul hstep hstep

theorem pell_first_two (n x A j : Nat) (ha : 0 < A) (hx : x * x = A + 1)
    (sol : Solution n (termAt x A j)) (cube : fact n < A ^ 3) :
    j + 1 = 1 ∨ j + 1 = 2 := by
  have hg := pellGrowth x A hx j
  unfold Solution at sol
  by_cases h : 3 ≤ j + 1
  · have hpow : A ^ 3 ≤ A ^ (j + 1) := Nat.pow_le_pow_right ha h
    omega
  · omega



def uAt (x A j : Nat) := (pairAt x A j).2

/-- Her iki katsayı için A'nın katlarını ayırıyoruz. -/
theorem expansion (x A j : Nat) :
    ∃ s t : Nat, termAt x A j = x ^ (j+1) + A*s ∧
      uAt x A j = (j+1)*x^j + A*t := by
  induction j with
  | zero => exact ⟨0, 0, by simp [termAt, pairAt], by simp [uAt, pairAt]⟩
  | succ j ih =>
    obtain ⟨s, t, hm, hu⟩ := ih
    refine ⟨s*x + uAt x A j, s + x*t, ?_, ?_⟩
    · change termAt x A j * x + A * uAt x A j = _
      rw [hm, Nat.pow_succ x (j+1)]
      grind
    · change termAt x A j + x * uAt x A j = _
      rw [hm, hu, Nat.pow_succ x j]
      grind

theorem baseCoprime (x A : Nat) (hx : x*x = A+1) : Nat.gcd A x = 1 := by
  have hd : Nat.gcd A x ∣ Nat.gcd A (x*x) := Nat.gcd_dvd_gcd_mul_left_right A x x
  rw [hx] at hd
  simpa using hd

/-- Ana eşitlik, dizinin tüm pozitif sıraları için. -/
theorem pell_gcd (x A j : Nat) (hx : x*x = A+1) :
    Nat.gcd A (uAt x A j) = Nat.gcd A (j+1) := by
  obtain ⟨s, t, hm, hu⟩ := expansion x A j
  rw [hu, Nat.gcd_add_mul_left_right]
  exact Nat.gcd_mul_left_right_of_gcd_eq_one
    (Nat.gcd_pow_right_of_gcd_eq_one (baseCoprime x A hx))

theorem pell_gcd_le (x A j : Nat) (hx : x*x = A+1) :
    Nat.gcd A (uAt x A j) ≤ j+1 := by
  rw [pell_gcd x A j hx]
  exact Nat.gcd_le_right _ (by omega)

theorem norm_step (x A m u : Nat) (hx : x*x = A+1) (hm : m*m = A*(u*u)+1) :
    (m*x+A*u)*(m*x+A*u) = A*((m+x*u)*(m+x*u))+1 := by
  grind

theorem pell_norm (x A j : Nat) (hx : x*x = A+1) :
    termAt x A j * termAt x A j = A*(uAt x A j * uAt x A j)+1 := by
  induction j with
  | zero => simpa [termAt, uAt, pairAt] using hx
  | succ j ih => exact norm_step x A _ _ hx ih

theorem pell_split (n x A j : Nat) (hx : x*x = A+1)
    (sol : Solution n (termAt x A j)) : fact n = A * (uAt x A j * uAt x A j) := by
  have hn := pell_norm x A j hx
  unfold Solution at sol
  omega

theorem succ_le_exp (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem factorial_upper (n : Nat) : fact n ≤ 2^(n*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      fact (n+1) = fact n * (n+1) := rfl
      _ ≤ 2^(n*n) * 2^n := Nat.mul_le_mul ih (succ_le_exp n)
      _ = 2^(n*n+n) := (Nat.pow_add ..).symm
      _ ≤ 2^((n+1)*(n+1)) := Nat.pow_le_pow_right (by decide) (by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega)

theorem rank_upper (n x A j : Nat) (ha : 2 ≤ A) (hx : x*x = A+1)
    (sol : Solution n (termAt x A j)) : j+1 ≤ n*n := by
  have h1 := Nat.pow_le_pow_left ha (j+1)
  have h2 := pellGrowth x A hx j
  have h3 := factorial_upper n
  unfold Solution at sol
  by_cases h : j+1 ≤ n*n
  · exact h
  have h4 : 2^(n*n) < 2^(j+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- Analitik girdinin tek n için gereken biçimi. Bu bir tanımdır. -/
def LargeGcd (n : Nat) : Prop :=
  ∀ A U : Nat, fact n = A*(U*U) → A^3 ≤ fact n → n*n < Nat.gcd A U

theorem rank_of_large_gcd (n x A j : Nat) (analytic : LargeGcd n)
    (ha : 2 ≤ A) (hx : x*x = A+1) (sol : Solution n (termAt x A j)) :
    j+1 = 1 ∨ j+1 = 2 := by
  apply pell_first_two n x A j (by omega) hx sol
  by_cases h : fact n < A^3
  · exact h
  have hlo := analytic A (uAt x A j) (pell_split n x A j hx sol) (by omega)
  have hhi := pell_gcd_le x A j hx
  have hr := rank_upper n x A j ha hx sol
  omega

/-- Pozitif ikinci koordinatı olan Pell çözümü. -/
def PositivePell (D m z : Nat) := 0 < z ∧ m*m = D*(z*z)+1

/-- Temel çözüm en küçük pozitif ikinci koordinata sahiptir. -/
def Fundamental (D x y : Nat) :=
  PositivePell D x y ∧ ∀ m z, PositivePell D m z → y ≤ z

theorem sq_lt_imp (a b : Nat) (h : a*a < b*b) : a < b := by
  by_cases h' : b ≤ a
  · have := Nat.mul_le_mul h' h'
    omega
  · omega

theorem sq_lt_of (a b : Nat) (h : a < b) : a*a < b*b := by
  have hs := Nat.mul_le_mul (show a+1 ≤ b by omega) (show a+1 ≤ b by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hs
  omega

theorem sq_inj (a b : Nat) (h : a*a = b*b) : a = b := by
  by_cases h' : a < b
  · have := sq_lt_of a b h'
    omega
  by_cases h'' : b < a
  · have := sq_lt_of b a h''
    omega
  omega

theorem inverse_pos (D x y m z : Nat)
    (hx : x*x = D*(y*y)+1) (hm : m*m = D*(z*z)+1) (hyz : y < z) :
    D*y*z < x*m ∧ m*y < x*z := by
  have h1 : (x*m)*(x*m) = (D*y*z)*(D*y*z) + D*(y*y) + D*(z*z) + 1 := by grind
  have h2 : (x*z)*(x*z) + y*y = (m*y)*(m*y) + z*z := by grind
  have h3 := sq_lt_of y z hyz
  exact ⟨sq_lt_imp _ _ (by omega), sq_lt_imp _ _ (by omega)⟩

theorem inverse_algebra (D x y m z v w : Nat)
    (hx : x*x = D*(y*y)+1) (hm : m*m = D*(z*z)+1)
    (hv : v + D*y*z = x*m) (hw : w + m*y = x*z) :
    m = x*v+D*y*w ∧ z = y*v+x*w ∧ v*v = D*(w*w)+1 := by
  have hh : m = x*v+D*y*w := by grind
  have hh' : z = y*v+x*w := by grind
  refine ⟨hh, hh', ?_⟩
  grind

theorem descend (D x y m z : Nat)
    (hxy : PositivePell D x y) (hmz : PositivePell D m z) (hyz : y < z) :
    ∃ v w : Nat, PositivePell D v w ∧ w < z ∧ m = x*v+D*y*w ∧ z = y*v+x*w := by
  obtain ⟨hy, hx⟩ := hxy
  obtain ⟨hz, hm⟩ := hmz
  obtain ⟨hv, hw⟩ := inverse_pos D x y m z hx hm hyz
  let v := x*m - D*y*z
  let w := x*z - m*y
  have hv' : 0 < v := by omega
  have hw' : 0 < w := by omega
  obtain ⟨hm', hz', hn⟩ := inverse_algebra D x y m z v w hx hm (by omega) (by omega)
  have hx' : 1 ≤ x := by
    cases x with
    | zero => simp at hx
    | succ j => omega
  have h1 : 0 < y*v := Nat.mul_pos hy hv'
  have h2 : w ≤ x*w := by simpa using Nat.mul_le_mul_right w hx'
  exact ⟨v, w, ⟨hw', hn⟩, by omega, hm', hz'⟩

theorem representation (D x y : Nat) (hf : Fundamental D x y) (z : Nat) :
    ∀ m, PositivePell D m z → ∃ j, m = termAt x (D*(y*y)) j ∧
      z = y * uAt x (D*(y*y)) j := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro m hm
    have hle := hf.2 m z hm
    by_cases hyz : z = y
    · subst z
      have heq := sq_inj m x (hm.2.trans hf.1.2.symm)
      exact ⟨0, heq, by simp [uAt, pairAt]⟩
    obtain ⟨v,w,hvw,hw,hm',hz'⟩ := descend D x y m z hf.1 hm (by omega)
    obtain ⟨j,hv',hw'⟩ := ih w hw v hvw
    let A := D*(y*y)
    change v = termAt x A j at hv'
    change w = y*uAt x A j at hw'
    refine ⟨j+1, ?_, ?_⟩
    · change m = termAt x A j * x + A * uAt x A j
      rw [hm', hv', hw']
      unfold A
      ac_rfl
    · change z = y*(termAt x A j + x * uAt x A j)
      rw [hz', hv', hw', Nat.mul_add]
      ac_rfl

theorem exists_fundamental (D z : Nat) :
    ∀ m, PositivePell D m z → ∃ x y, Fundamental D x y := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro m hm
    by_cases h : ∃ v w, PositivePell D v w ∧ w < z
    · obtain ⟨v,w,hvw,hw⟩ := h
      exact ih w hw v hvw
    refine ⟨m,z,hm,?_⟩
    intro v w hvw
    by_cases hle : z ≤ w
    · exact hle
    exact False.elim (h ⟨v,w,hvw,by omega⟩)

def FirstTwo (D x y m z : Nat) : Prop :=
  (m = x ∧ z = y) ∨ (m = x*x+D*(y*y) ∧ z = 2*x*y)

theorem first_two_of_large_gcd (n D x y m z : Nat) (analytic : LargeGcd n)
    (hD : 2 ≤ D) (hf : Fundamental D x y) (hsplit : fact n = D*(z*z))
    (hm : Solution n m) (hz : 0 < z) : FirstTwo D x y m z := by
  have hn : PositivePell D m z := ⟨hz, by unfold Solution at hm; omega⟩
  obtain ⟨j, hm', hz'⟩ := representation D x y hf z m hn
  have hy := hf.1.1
  have hyy := Nat.mul_pos hy hy
  have hA : 2 ≤ D*(y*y) := by
    have := Nat.mul_le_mul hD (show 1 ≤ y*y by omega)
    omega
  have hsol : Solution n (termAt x (D*(y*y)) j) := by rw [← hm']; exact hm
  have h := rank_of_large_gcd n x (D*(y*y)) j analytic hA hf.1.2 hsol
  have hh : j = 0 ∨ j = 1 := by omega
  rcases hh with h0 | h1
  · subst j
    left
    exact ⟨hm', by simpa [uAt, pairAt] using hz'⟩
  · subst j
    right
    constructor
    · simpa [termAt, pairAt] using hm'
    · simp [uAt, pairAt] at hz'
      grind

def AnalyticInput : Prop := ∃ N : Nat, ∀ n, N ≤ n → LargeGcd n

def EventualFirstTwo : Prop :=
  ∃ N : Nat, ∀ n D m z : Nat, N ≤ n → 2 ≤ D → 0 < z →
    fact n = D*(z*z) → Solution n m →
    (∃ x y, Fundamental D x y) ∧
    (∀ x y, Fundamental D x y → FirstTwo D x y m z)

theorem eventual_first_two (h : AnalyticInput) : EventualFirstTwo := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N, ?_⟩
  intro n D m z hn hd hz hs hm
  have hp : PositivePell D m z := ⟨hz, by unfold Solution at hm; omega⟩
  exact ⟨exists_fundamental D z m hp, fun x y hf =>
    first_two_of_large_gcd n D x y m z (hN n hn) hd hf hs hm hz⟩

/-! ## Analitik girdiyi yalnız asal kuvvetleriyle ifade etme -/

def PrimeLaw (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b, p ∣ a*b → p ∣ a ∨ p ∣ b

theorem odd_hits (p t A U r : Nat) (hp : PrimeLaw p)
    (hr : ¬ p ∣ r) (heq : A*(U*U) = p^(2*t+1)*r) : p ∣ A := by
  by_cases hA : p ∣ A
  · exact hA
  have hpos : 0 < p := by have := hp.1; omega
  induction t generalizing U with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one] at heq
    have hd : p ∣ A*(U*U) := by rw [heq]; exact Nat.dvd_mul_right ..
    have hd' := (hp.2 A _ hd).resolve_left hA
    have hu : p ∣ U := (hp.2 U U hd').elim id id
    obtain ⟨v,rfl⟩ := hu
    have he : p*(p*(A*(v*v))) = p*r := by rw [← heq]; ac_rfl
    have he' := Nat.mul_left_cancel hpos he
    exact False.elim (hr ⟨A*(v*v), he'.symm⟩)
  | succ t ih =>
    have he : p^(2*(t+1)+1) = (p*p)*p^(2*t+1) := by
      rw [show 2*(t+1)+1 = 2+(2*t+1) by omega, Nat.pow_add]
      simp [Nat.pow_succ]
    rw [he] at heq
    have hd : p ∣ A*(U*U) := by
      rw [heq]
      exact ⟨p*p^(2*t+1)*r, by ac_rfl⟩
    have hd' := (hp.2 A _ hd).resolve_left hA
    have hu : p ∣ U := (hp.2 U U hd').elim id id
    obtain ⟨v,rfl⟩ := hu
    apply ih v
    apply Nat.mul_left_cancel (Nat.mul_pos hpos hpos)
    calc
      _ = A*((p*v)*(p*v)) := by ac_rfl
      _ = _ := by rw [heq, Nat.mul_assoc]

theorem peel_power (p e A V : Nat) (hp : PrimeLaw p) (hv : ¬ p ∣ V)
    (hd : p^e ∣ A*V) : p^e ∣ A := by
  induction e generalizing A with
  | zero => simp
  | succ e ih =>
    have heq : p^(e+1) = p*p^e := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [heq] at hd ⊢
    have hpA := (hp.2 A V (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)).resolve_right hv
    obtain ⟨a,rfl⟩ := hpA
    rw [Nat.mul_assoc] at hd
    have hd' := Nat.dvd_of_mul_dvd_mul_left (show 0 < p by have := hp.1; omega) hd
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (ih _ hd')

/-- B, F'nin tam tek üs taşıyan, farklı asal kuvvetlerinin çarpımı.
    Her üs en fazla M. Boş çarpıma izin verilir. -/
inductive OddProduct (F M : Nat) : Nat → Prop where
  | one : OddProduct F M 1
  | step (p t r B : Nat) (hp : PrimeLaw p) (hr : ¬ p ∣ r)
      (heq : F = p^(2*t+1)*r) (bound : 2*t+1 ≤ M)
      (cop : Nat.Coprime (p^(2*t+1)) B) (rest : OddProduct F M B) :
      OddProduct F M (p^(2*t+1)*B)

theorem odd_product_dvd (F M B A U : Nat) (hs : F = A*(U*U))
    (hb : OddProduct F M B) : B ∣ A * (Nat.gcd A U)^M := by
  induction hb with
  | one => simp
  | step p t r B hp hr heq bound cop rest ih =>
    apply cop.mul_dvd_of_dvd_of_dvd _ ih
    have hA := odd_hits p t A U r hp hr (hs.symm.trans heq)
    by_cases hu : p ∣ U
    · have hg := Nat.dvd_gcd hA hu
      have hpow : p^(2*t+1) ∣ (Nat.gcd A U)^(2*t+1) :=
        (Nat.pow_dvd_pow_iff (by omega)).mpr hg
      exact Nat.dvd_trans (Nat.dvd_trans hpow (Nat.pow_dvd_pow _ bound)) (Nat.dvd_mul_left ..)
    · have hv : ¬ p ∣ U*U := fun hd => hu ((hp.2 U U hd).elim id id)
      have hd : p^(2*t+1) ∣ A*(U*U) := ⟨r, hs.symm.trans heq⟩
      exact Nat.dvd_trans (peel_power p _ A _ hp hv hd) (Nat.dvd_mul_right ..)

def MassCondition (n : Nat) : Prop :=
  ∃ M B : Nat, OddProduct (fact n) M B ∧ fact n * ((n*n)^M)^3 < B^3

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (by omega)

theorem large_gcd_of_mass (n : Nat) (mass : MassCondition n) : LargeGcd n := by
  obtain ⟨M,B,hB,hbig⟩ := mass
  intro A U hs hsmall
  by_cases h : n*n < Nat.gcd A U
  · exact h
  have ha : 0 < A := by
    have hf := fact_pos n
    cases A with
    | zero => simp at hs; omega
    | succ a => omega
  have hd := odd_product_dvd _ _ _ _ _ hs hB
  have hpos := Nat.mul_pos ha (Nat.pow_pos (n := M) (Nat.gcd_pos_of_pos_left U ha))
  have hle := Nat.le_of_dvd hpos hd
  have hpow : (Nat.gcd A U)^M ≤ (n*n)^M := Nat.pow_le_pow_left (by omega) M
  have hc : B^3 ≤ fact n * ((n*n)^M)^3 := calc
    B^3 ≤ (A * (Nat.gcd A U)^M)^3 := Nat.pow_le_pow_left hle 3
    _ = A^3 * ((Nat.gcd A U)^M)^3 := Nat.mul_pow ..
    _ ≤ _ := Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hpow 3)
  omega

/-- Sander'den yazılı olarak çıkarılan koşul. Burada kanıtlanmadı. -/
def EventualMass : Prop := ∃ N : Nat, ∀ n, N ≤ n → MassCondition n

theorem pell_from_mass (h : EventualMass) : EventualFirstTwo := by
  obtain ⟨N,hN⟩ := h
  apply eventual_first_two
  exact ⟨N, fun n hn => large_gcd_of_mass n (hN n hn)⟩

end Brocard
#check Brocard.pell_gcd
#check Brocard.representation
#check Brocard.pell_from_mass
#print axioms Brocard.pell_gcd
#print axioms Brocard.pell_from_mass
