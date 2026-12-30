import RegularPairSum
import RegularTileIntegral
import RegularPeriodTest
import RegularStrong

/-!
# Every weak zero mode on the magnetic cube satisfies the full-cover equation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}

def weakCell (ε : ℝ) (X : CellSpace) : Prop :=
  ∀ f : Vec → Fiber, ∀ h : ContDiff ℝ ∞ f, periodicColor f →
    ⟪X,physicalField (regular_dirac ε h).continuous⟫_ℂ = 0

theorem fixed_weak {s : Selection} {X : CellSpace} (h : X ∈ continuumSpace s) :
    weakCell s.ε X :=
  fun _ a b => weak_kernel h (regular_two a) b

theorem unfold_test (X : CellSpace) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    (∫ x, ⟪seamExtension X x,f x⟫_ℂ) = ∫ x, ⟪X x,periodTest f x⟫_ℂ ∂unitMeasure := by
  rw [average_period X a b,sum_tiles (regular_pairing (cell_locally_integrable X) a.continuous b)]
  exact tsum_congr fun k => tile_pair k X f

theorem extension_weak {X : CellSpace} (t : weakCell ε X) : weakCover ε (seamExtension X) := by
  intro f a b
  rw [unfold_test X (regular_dirac ε a) (dirac_compact ε a b),←period_dirac ε a b]
  have q := period_regular a b
  have h := t _ q (period_seam b)
  rw [L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [field_eval (regular_dirac ε q).continuous] with x p
  rw [p]

theorem weak_cell_mode {X : CellSpace} (t : weakCell ε X) :
    ∃ v : Vec → Fiber, ContDiff ℝ ∞ v ∧ v =ᵐ[volume] seamExtension X ∧ harmonic ε v :=
  harmonic_representative (cell_locally_integrable X) (extension_weak t)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fixed_weak
#print axioms XuGap.MagneticGrid.unfold_test
#print axioms XuGap.MagneticGrid.extension_weak
#print axioms XuGap.MagneticGrid.weak_cell_mode
