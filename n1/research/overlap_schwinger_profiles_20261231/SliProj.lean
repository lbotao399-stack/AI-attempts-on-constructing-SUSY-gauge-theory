import SliPair
import AmProject

/-!
# The invariant projection of the integrated Euclidean representative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}
variable {w : Window} {f : Probe w} {g : Test}
variable {T : Theory}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

def lifted (g : Fin m → Test) (r : ℝ) (j : Fin m) : Test :=
  PointProfiles.dilate r (g j)

def packets (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth)
    (P : Fin m → Probe w) (r d : ℝ) (W V : T.L) : T.H :=
  ∑ j, assemble (P j).f (block A r d w W V)

theorem invariant_bra (b : Fields T) (sp : T.U.SpectrumIn forwardCone) (hk : IsHeat κ)
    (a : PointField T κ A) {P : Fin m → Probe w} {g : Fin m → Test}
    (h : ∀ j, Lift κ (P j) (g j)) (hr : 0 < r) (hd : w.hi < d) (W V : T.L)
    {u : T.U.smooth} (hu : Fixed T u) :
    ⟪(u : T.H),SectorMoments.productVector (whole T) (lifted g r) W V⟫_ℂ =
      ⟪(u : T.H),packets A P r d W V⟫_ℂ := by
  rw [SectorMoments.productVector,packets,inner_sum,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [double_value b W V _ u,block_integral b sp hk a (h j) hr hd W V hu]
  rfl

theorem fixed_packets (b : Fields T) (sp : T.U.SpectrumIn forwardCone) (hk : IsHeat κ)
    (a : PointField T κ A) {P : Fin m → Probe w} {g : Fin m → Test}
    (h : ∀ j, Lift κ (P j) (g j)) (hr : 0 < r) (hd : w.hi < d) (W V : T.L) :
    (proj T (SectorMoments.productVector (whole T) (lifted g r) W V) : T.H) =
      (proj T (packets A P r d W V) : T.H) := by
  refine MixedVacuum.fixed_eq (fixed_proj _) (fixed_proj _) ?_
  intro u hu
  rw [test_proj hu,test_proj hu]
  exact invariant_bra b sp hk a h hr hd W V (u := ⟨u,smooth_fixed hu⟩) hu

#print axioms SmoothProfiles.lifted
#print axioms SmoothProfiles.packets
#print axioms SmoothProfiles.invariant_bra
#print axioms SmoothProfiles.fixed_packets
end SmoothProfiles
