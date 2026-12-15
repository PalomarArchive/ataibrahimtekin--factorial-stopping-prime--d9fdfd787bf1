module

public import StoppingPrime.GcdMinimum

@[expose] public section
open Finset

/-!
# Existence of feasible decompositions

A feasible decomposition `n! = a * u ^ 2`, `a ^ 3 ≤ n!`, exists exactly when
`n ∉ {2, 3, 4, 5, 7, 8, 13}`. The classification of the stopping cutoff is
`AsalSecim.stop_exists_classification`; this file transfers it to arbitrary
feasible pairs.
-/

namespace AsalSecim.Gn

/-- Sharing more candidates can only decrease `genA`. -/
theorem genA_anti (n : ℕ) {S T : Finset ℕ} (h : S ⊆ T) : genA n T ≤ genA n S := by
  unfold genA
  apply Finset.prod_le_prod'
  intro p hp
  apply Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.pos
  by_cases he : exponent n p % 2 = 0
  · simp [he]
  · by_cases hS : p ∈ S
    · simp [he, hS, h hS]
    · by_cases hT : p ∈ T
      · simp only [he, hS, hT, if_true, if_false]
        have : exponent n p ≠ 0 := fun h0 => he (by simp [h0])
        omega
      · simp [he, hS, hT]

/-- Every feasible pair has first coordinate at least `prefixA n n`. -/
theorem terminal_le_of_feasible {n a v : ℕ} (h : feasible n a v) : prefixA n n ≤ a := by
  have hd := genA_dvd h
  have h1 : genA n ((candidates n).filter (fun q => q ∣ Nat.gcd a v)) ≤ a :=
    Nat.le_of_dvd h.1 hd
  have h2 : prefixA n n ≤ genA n ((candidates n).filter (fun q => q ∣ Nat.gcd a v)) := by
    rw [prefixA_eq]
    apply genA_anti
    intro q hq
    have hc := (Finset.mem_filter.mp hq).1
    exact Finset.mem_filter.mpr ⟨hc, by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hc).1; omega⟩
  exact h2.trans h1

/-- A feasible pair exists if and only if the stopping cutoff exists. -/
theorem feasible_exists_iff_stop (n : ℕ) :
    (∃ a u, feasible n a u) ↔ ∃ p, stop n = some p := by
  constructor
  · rintro ⟨a, v, h⟩
    rw [stop_some_iff_terminal]
    calc (prefixA n n) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (terminal_le_of_feasible h) 3
      _ ≤ n.factorial := h.2.2.2
  · rintro ⟨p, hp⟩
    exact ⟨prefixA n p, uOf n p, prefixA_pos n p, uOf_pos n p, prefixA_mul_u n p,
      (stop_spec hp).1⟩

/-- **Existence.** A feasible decomposition of `n!` exists exactly when
`n ∉ {2, 3, 4, 5, 7, 8, 13}`. -/
theorem feasible_exists_classification (n : ℕ) :
    (∃ a u, feasible n a u) ↔ n ∉ ([2,3,4,5,7,8,13] : List ℕ) := by
  rw [feasible_exists_iff_stop, stop_exists_classification]

#print axioms feasible_exists_classification
end AsalSecim.Gn
