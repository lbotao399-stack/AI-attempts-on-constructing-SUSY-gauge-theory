import ExactContacts.CellKernel

/-!
# The orthogonal projection onto the smooth twisted kernel
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

open XuGap.MagneticKernel (cellMode)

theorem smooth_projection (s : Selection) :
    limitingProjection s = planeProj (continuumSpace s) ∧
    LinearMap.range (cellMode s.ε) = continuumSpace s := by
  refine ⟨?_,XuGap.MagneticKernel.mode_range s⟩
  have f (x : CellSpace) : planeProj (continuumSpace s) (limitingProjection s x) =
      limitingProjection s x := (plane_fixes _).mpr (fixed_iff.mpr (limit_fixed s x))
  have g (y : CellSpace) : limitingProjection s (planeProj (continuumSpace s) y) =
      planeProj (continuumSpace s) y := fixed_iff.mp (plane_image (continuumSpace s) y)
  ext1 x
  refine ext_inner_right ℂ fun y => ?_
  rw [← f,plane_inner,limit_inner,g,← plane_inner]

omit [NeZero n] in
theorem EvenTime.shrink {ρ σ : ℝ} (a : EvenTime s (meshCost (chartPrice s) ρ n) n)
    (h : σ ≤ ρ) (v : 0 ≤ σ) : EvenTime s (meshCost (chartPrice s) σ n) n := by
  refine { a with bound := ?_ }
  have p := fine_nonneg
  have b := uniform_color.choose_spec.1
  have d := s.hD
  have c := chart_positive s
  have e := slope_positive
  apply le_trans _ a.bound
  rw [mesh_split,mesh_split,abs_of_nonneg (by positivity)]
  have x := v.trans h
  rw [abs_of_nonneg (by positivity)]
  gcongr

omit [NeZero n] in
theorem shrink_chart {ρ σ : ℝ} (a : (chartPrice s + 4*ρ*n)*(n:ℝ)⁻¹^2 ≤ 1/960)
    (h : σ ≤ ρ) : (chartPrice s + 4*σ*n)*(n:ℝ)⁻¹^2 ≤ 1/960 := by
  refine le_trans ?_ a
  gcongr

theorem physical_projection {ρ : ℝ} (r : 0 < ρ)
    (g : EvenTime s (meshCost (chartPrice s) ρ n) n)
    (v : (chartPrice s + 4*ρ*n)*(n:ℝ)⁻¹^2 ≤ 1/960)
    (d : gridRange s (n*2))
    (q : U ∈ patch (XuGap.MagneticGrid.reference s.ε n) (ρ/n)) :
    ‖planeProj (actualModes U) - planeProj (continuumSpace s)‖ ≤
      doubledRate s (fineCost*uniform_color.choose*chartPrice s)*(n:ℝ)⁻¹ +
        4*((1536/s.ε)*meshSlope*ρ) := by
  have a := (patch_control r g v q).1
  rw [projection_on a,← (smooth_projection s).1,← doubled_cost _ _ _ (chart_positive _).le r.le]
  exact double_projection d a

end ExactContacts.Marked
