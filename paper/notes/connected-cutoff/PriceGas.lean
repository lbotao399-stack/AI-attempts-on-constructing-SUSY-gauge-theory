import PricePackets

/-! # Exact contribution of the attached face factors to the compulsory gas -/

set_option maxHeartbeats 850000
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start
open scoped Classical

variable {G : Gauge} {n : Side} {D : Clip} {a : BudgetPoint}

theorem priceAttach_registry (r : ℝ → ℝ) (ha : 2 ≤ a.B) (X : Support n)
    (U : Config G n) :
    (∏ i ∈ registry a X, priceAttach r (inventory n i) U) = priceAttach r X U := by
  have hs : ∀ q ∈ parts a X, Ac.Spark (pad a) q :=
    fun _ hq => (Ac.lives (pad a) X hq).2
  rw [registry, Finset.prod_image (code_inj hs), ← priceAttach_parts r ha X U]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [(code_props a q (hs q hq)).2.2]

/-- Factor the occurrence before taking the sum. Only the raw product needs
to be tested for zero, so a vanishing attachment requires no cancellation. -/
theorem pricePackets_occurrence (f r : ℝ → ℝ) (ha : 2 ≤ a.B) (b : ℝ)
    (U : Config G n) (s : Finset ℕ) :
    (pricePackets G n f r D a b).gasOccurrence a s U =
      (raw G n D a b).gasOccurrence a s U * priceAttach r (flags a.threshold U) U := by
  let A := raw G n D a b
  have had : (pricePackets G n f r D a b).admissible a U s ↔
      (raw G n D a b).admissible a U s := Iff.rfl
  unfold Activities.gasOccurrence
  by_cases h : (raw G n D a b).admissible a U s
  · simp only [if_pos (had.mpr h), if_pos h]
    change (∏ i ∈ s, A.K i U * priceAttach r (inventory n i) U) =
      (∏ i ∈ s, A.K i U) * priceAttach r (flags a.threshold U) U
    rw [Finset.prod_mul_distrib]
    by_cases hz : (∏ i ∈ s, A.K i U) = 0
    · simp only [hz, zero_mul]
    have hact : ∀ i ∈ s, actual n a i := fun i hi =>
      admitted_actual (G := G) (c := D) (β := b) (U := U) ((Finset.prod_ne_zero_iff.mp hz) i hi)
    have he : s = registry a (flags a.threshold U) :=
      active_reconstruct h.1 h.2 hact
    refine congrArg (fun t => (∏ i ∈ s, A.K i U) * t) ?_
    rw [he]
    exact priceAttach_registry r ha _ U
  · simp only [if_neg (mt had.mp h), if_neg h, zero_mul]

theorem pricePackets_gas (f r : ℝ → ℝ) (hD : Decent D a) (b : ℝ) (U : Config G n) :
    (pricePackets G n f r D a b).gas a U =
      Real.exp (-b * (share * ∑ i : Key n, Key.owed D a i U)) *
        priceAttach r (flags a.threshold U) U := by
  rw [← gas_raw (β := b) hD U]
  unfold Activities.gas
  rw [← tsum_mul_right]
  exact tsum_congr (pricePackets_occurrence (D := D) f r hD.radius b U)

end Paper.Occupied
