import Su2Spatial.CollarBox

/-! Upper and lower bounds exponential in the number of sites. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {n : Shape}

theorem gauge_ceiling (β M : ℝ) (hM : 1 ≤ M)
    (hu : ∀ u : SU2, plaquetteWeight β (fundamental u) ≤ M) (U : Config n) :
    gaugeDensity β U ≤ (M^16)^Fintype.card (Site n) := by
  have hp (x : Site n) (i j : Fin 4) :
      0 ≤ if i < j then plaquetteWeight β (plaquette U x i j) else 1 := by
    split
    · exact plaquette_nonneg _ _
    · exact zero_le_one
  have h : gaugeDensity β U ≤ ∏ _x : Site n, ∏ _i : Fin 4, ∏ _j : Fin 4, M := by
    refine Finset.prod_le_prod (fun x _ => Finset.prod_nonneg (fun i _ =>
      Finset.prod_nonneg (fun j _ => hp x i j))) (fun x _ => ?_)
    refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun j _ => hp x i j))
      (fun i _ => Finset.prod_le_prod (fun j _ => hp x i j) (fun j _ => ?_))
    split
    · rw [plaquette_eq]; exact hu _
    · exact hM
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul M 4 4,show 4*4=(16:ℕ) from rfl] using h

theorem gauge_floor (β c : ℝ) (D : Set SU2) (hc : 0 < c) (hc' : c ≤ 1)
    (hl : ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, ∀ z ∈ D,
      c ≤ plaquetteWeight β (fundamental (u * v * w⁻¹ * z⁻¹)))
    (U : Config n) (hU : ∀ i, U i ∈ D) :
    (c^16)^Fintype.card (Site n) ≤ gaugeDensity β U := by
  have h : (∏ _x : Site n, ∏ _i : Fin 4, ∏ _j : Fin 4, c) ≤ gaugeDensity β U := by
    refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ =>
      Finset.prod_nonneg (fun _ _ => hc.le))) (fun x _ => ?_)
    refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => hc.le))
      (fun i _ => Finset.prod_le_prod (fun _ _ => hc.le) (fun j _ => ?_))
    split
    · rw [plaquette_eq]
      exact hl _ (hU _) _ (hU _) _ (hU _) _ (hU _)
    · exact hc'
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul c 4 4,show 4*4=(16:ℕ) from rfl] using h

theorem product_mass (n : Shape) (D : Set SU2) :
    (linkMeasure n).real (Set.univ.pi (fun _ : Link n => D)) =
      (gaugeHaar.real D ^ 4) ^ Fintype.card (Site n) := by
  rw [Measure.real_def,linkMeasure,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
    links_count,ENNReal.toReal_pow,pow_mul]
  rfl

end Thermal.Su2Construction
end
