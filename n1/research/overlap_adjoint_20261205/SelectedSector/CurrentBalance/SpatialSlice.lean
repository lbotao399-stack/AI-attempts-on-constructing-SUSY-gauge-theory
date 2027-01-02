import SelectedSector.TimeWords
import SelectedSector.CurrentProfile

/-! Time has component label zero. The remaining three components form the spatial test argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff

def spatialPart : E4 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Fin 3 =>
      (EuclideanSpace.proj j.succ : E4 →L[ℝ] ℝ)))

theorem spatialPart_apply (x : E4) (j : Fin 3) :
    spatialPart x j = x j.succ := rfl

theorem spatialPart_le (x : E4) (j : Fin 3) :
    |x j.succ| ≤ ‖spatialPart x‖ := PiLp.norm_apply_le (spatialPart x) j

theorem compact_slab {f : E4 → ℂ} {r : ℝ}
    (box : ∀ x ∈ Function.support f, ∀ μ : Fin 4, |x μ| ≤ r) :
    HasCompactSupport f := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have h : IsCompact (Set.univ.pi (fun _ : Fin 4 => Icc (-r) r)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine HasCompactSupport.of_support_subset_isCompact
    (h.image e.symm.continuous) ?_
  intro x hx
  exact ⟨e x,fun j _ => abs_le.mp (box x hx j),e.symm_apply_apply x⟩

structure CurrentTest (P : CurrentProfile) where
  space : EuclideanSpace ℝ (Fin 3) → ℝ
  time : ℝ → ℝ
  spatial : ContDiff ℝ ∞ space
  temporal : ContDiff ℝ ∞ time
  ball : ∀ z, space z ≠ 0 → ‖z‖ ≤ 1
  unit : ∀ s, time s ≠ 0 → |s| ≤ 1
  positive : ∀ s, 0 ≤ time s
  area : (∫ t, time t) = 1
  corr : ∀ z, P.χ z = ∫ y, space y * space (y-z)

#print axioms XuGap.SelectedSector.spatialPart
#print axioms XuGap.SelectedSector.spatialPart_apply
#print axioms XuGap.SelectedSector.spatialPart_le
#print axioms XuGap.SelectedSector.compact_slab
#print axioms XuGap.SelectedSector.CurrentTest
end XuGap.SelectedSector
