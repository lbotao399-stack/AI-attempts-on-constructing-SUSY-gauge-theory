import Regularity.FineResponse
import Regularity.LocalProfile

/-!
# The same disk constants and powers for every selected magnetic kernel
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

variable {h k : C(UnitBox,ℝ)} {L r t z w C : ℝ} {N : ℕ}

def diskProfile (h : C(UnitBox,ℝ)) (r z : ℝ) := DiskLower (fun x => h (boxClip x)) r z

theorem active_disk (p : active h) : ∃ r z, diskProfile h r z := by
  apply local_profile (h.continuous.comp clip_continuous) (fun x _ => p.1 _)
  obtain ⟨x,d⟩ := p.2
  exact ⟨x,x.property,by rw [Function.comp_apply,clip_fixes];exact d⟩

theorem selection_in_range (s : Selection) : s.ε ∈ Set.Icc (-1:ℝ) 1 :=
  ⟨le_trans (by norm_num) s.shift.1.le,le_trans s.shift.2.1 (by norm_num)⟩

theorem Estimate.selected (e : Estimate C L N) (p : diskProfile h r z) (s : Selection) :
    lowerForm (continuumSpace s) (multiplier h) (r * coefficient L N * z^(4*N)) := by
  rw [projection_weak]
  exact e.profile_bound p (product_ae h) (selection_in_range s)

theorem Estimate.frame_floor (e : Estimate C L N)
    (p : diskProfile h r z) (q : diskProfile k t w) (l : FixedLines s x y) :
    ∃ v : ℝ, 2 * ((coefficient L N)^2 * r * t * (z*w)^(4*N)) ≤ v ∧
      continuumPair h k x y = v := by
  have a := coefficient_pos L N
  have b : 0 < r := p.height
  have d : 0 < t := q.height
  have i : 0 < z := p.scale
  have j : 0 < w := q.scale
  rw [mul_pow z w,show
    2 * ((coefficient L N)^2 * r * t * (z^(4*N)*w^(4*N))) =
      2*(r * coefficient L N * z^(4*N))*(t * coefficient L N * w^(4*N)) by ring]
  exact frame_lower l (by positivity) (by positivity) (e.selected p s) (e.selected q s)

#print axioms XuGap.MagneticGrid.Regularity.diskProfile
#print axioms XuGap.MagneticGrid.Regularity.active_disk
#print axioms XuGap.MagneticGrid.Regularity.selection_in_range
#print axioms XuGap.MagneticGrid.Regularity.Estimate.selected
#print axioms XuGap.MagneticGrid.Regularity.Estimate.frame_floor

end XuGap.MagneticGrid.Regularity
