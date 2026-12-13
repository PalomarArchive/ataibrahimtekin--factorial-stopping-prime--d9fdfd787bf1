module

public import StoppingPrime.GcdMinimum
public import StoppingPrime.GcdGrowth

@[expose] public section

/-! Gₙ sonuçlarının birleşik ifadesi. -/
namespace AsalSecim.GnSonuc
open Filter
open scoped Topology

/-- Arşivdeki `PublicationClaim`: analitik tahmin, durma asalının varlığı ve limiti,
en küçük EBOB'un yapısı (Teorem 2) ve büyüme hızı (Teorem 3). -/
theorem publication_claim : PublicationClaim :=
  reduction
    (analytic_from_windows paperK paperK_tendsto Bands.low_unconditional
      UpperPhase.high_unconditional)
    Gn.minimum_eventually Gn3.density

/-- Teorem 2, açık yazılışıyla. -/
theorem teorem2 :
    ∀ᶠ n : ℕ in atTop, ∃ p u, stop n = some p ∧ feasible n (prefixA n p) u ∧
      Nat.gcd (prefixA n p) u = prefixG n p ∧
      ∀ a v, feasible n a v → prefixG n p ≤ Nat.gcd a v :=
  Gn.minimum_eventually

/-- Teorem 3, açık yazılışıyla. -/
theorem teorem3 :
    Tendsto (fun n : ℕ => Real.log (prefixG n (lastPrime n) : ℝ) / (n : ℝ)^(1/3 : ℝ))
      atTop (𝓝 (Real.exp (Real.eulerMascheroniConstant + 2/3) / 2 / 2)) :=
  Gn3.gcd_limit

#check @publication_claim
#check @teorem2
#check @teorem3
#print axioms publication_claim
#print axioms teorem2
#print axioms teorem3
end AsalSecim.GnSonuc
