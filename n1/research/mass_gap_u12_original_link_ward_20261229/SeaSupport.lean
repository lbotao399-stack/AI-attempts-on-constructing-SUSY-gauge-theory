import XuGap.SeaLaw
import XuGap.SeaActual
import XuGap.SeaPropagator
import XuGap.EquationUnits

/-!
# The admitted open set and the actual matrix functions

The continuous extension is used only to prove relative continuity
on the admitted set. No inverse of the extension is needed anywhere.
-/

noncomputable section
open MeasureTheory Filter
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.Measured.Sea

def supportSet (n : ℕ) [NeZero n] (β : ℝ) : Set (Config n) := {U | gaugeDensity β U ≠ 0}

variable {n : ℕ} [NeZero n] (β : ℝ)

theorem support_open : IsOpen (supportSet n β) :=
  isOpen_ne_fun (XuGap.ActualU1GaugeContinuityU01.gaugeDensity_continuous β) continuous_const

def supportGrid (U : supportSet n β) := seaHeights (β := β) U.val U.property

theorem overlap_cont :
    Continuous (fun U : supportSet n β => overlap U.val) := by
  have h (U : supportSet n β) :
      overlap U.val = -charge * majoranaExtension U.val masslessTuning := by
    rw [majoranaExtension_eq_actual β _ _ (actual_slack_admitted β U.val U.property),
      majoranaMatrix,massive_zero,← mul_assoc,charge_inverse,one_mul]
  simp only [h]
  exact continuous_const.mul ((majoranaExtension_continuous _).comp continuous_subtype_val)

theorem square_cont :
    Continuous (fun U : supportSet n β => square U.val) := by
  have h : Continuous (fun U : supportSet n β => hermD U.val) :=
    continuous_const.mul (overlap_cont β)
  exact h.mul h

theorem sea_cont (m : ℝ) :
    Continuous (fun U : supportSet n β => massive U.val m) :=
  continuous_const.add (continuous_const.smul (overlap_cont β))

variable {m : ℝ} (hm : 0 < m)
include hm

theorem inverse_cont :
    Continuous (fun U : supportSet n β => (massive U.val m)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro U
  have h : (massive U.val m).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (massive_unit β U.val m U.property hm))
  have hi : ContinuousAt Ring.inverse (massive U.val m).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  have hc : ContinuousAt (fun V : supportSet n β => massive V.val m) U :=
    (sea_cont β m).continuousAt
  exact (continuousAt_matrix_inv _ hi).comp (f := fun V : supportSet n β => massive V.val m) hc

theorem green_cont :
    Continuous (fun U : supportSet n β => green U.val m) :=
  (continuous_const.sub (overlap_cont β)).mul (inverse_cont β hm)

omit hm in
theorem from_support {E : Type} [MeasurableSpace E] [Zero E]
    (e : Even n) (m : ℝ) (f : Config n → E)
    (hf : Measurable (fun U : supportSet n β => f U.val)) :
    AEMeasurable f (probability n β m) := by
  classical
  have h := hf.dite (measurable_const (a := (0:E))) (support_open β).measurableSet
  refine ⟨_,h,(admitted β m e).mono ?_⟩
  intro U hu
  dsimp only
  rw [dif_pos (show U ∈ supportSet n β from hu)]

#print axioms XuGap.Measured.Sea.supportSet
#print axioms XuGap.Measured.Sea.support_open
#print axioms XuGap.Measured.Sea.supportGrid
#print axioms XuGap.Measured.Sea.overlap_cont
#print axioms XuGap.Measured.Sea.square_cont
#print axioms XuGap.Measured.Sea.sea_cont
#print axioms XuGap.Measured.Sea.inverse_cont
#print axioms XuGap.Measured.Sea.green_cont
#print axioms XuGap.Measured.Sea.from_support

end XuGap.Measured.Sea
