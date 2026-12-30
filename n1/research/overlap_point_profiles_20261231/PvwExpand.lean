import PvwWord
import AmProject

/-!
# The projected two-field vector is unchanged by the positive-time replacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {T : Theory} {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}
variable {m p : ℕ} {r d : ℝ}

def representative {T : Theory}
    (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth)
    (P : Probes m p) (r d : ℝ) (W V : T.L) : T.H :=
  ∑ j, ∑ i, ∑ l, weight r P j i l • pairVector A r d W V (P.site j i) (P.site j l)

theorem bra (b : Fields T) (sp : T.U.SpectrumIn forwardCone) (hk : IsHeat κ)
    (a : PointField T κ A) (hr : 0 < r) (hd : 0 < d) (P : Probes m p) (W V : T.L)
    {u : T.U.smooth} (hu : Fixed T u) :
    ⟪(u : T.H),SectorMoments.productVector (whole T) (liftTest κ P r) W V⟫_ℂ =
      ⟪(u : T.H),representative A P r d W V⟫_ℂ := by
  have c := core b sp
  rw [SectorMoments.productVector,representative,inner_sum,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [double_value b W V _ u,lift_field c hk P hr j W hu,
    lift_field c hk P hr j V b.vacuum_trans,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left,inner_smul_right,inner_smul_right,pair_value c hk a hr hd W V _ _ hu]
  exact (mul_assoc _ _ _).symm

theorem projection (b : Fields T) (sp : T.U.SpectrumIn forwardCone) (hk : IsHeat κ)
    (a : PointField T κ A) (hr : 0 < r) (hd : 0 < d) (P : Probes m p) (W V : T.L) :
    (proj T (SectorMoments.productVector (whole T) (liftTest κ P r) W V) : T.H) =
      (proj T (representative A P r d W V) : T.H) := by
  refine MixedVacuum.fixed_eq (fixed_proj _) (fixed_proj _) ?_
  intro u hu
  rw [test_proj hu,test_proj hu]
  exact bra b sp hk a hr hd P W V (u := ⟨u,smooth_fixed hu⟩) hu

#print axioms PointProfiles.representative
#print axioms PointProfiles.bra
#print axioms PointProfiles.projection
end PointProfiles
