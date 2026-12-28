import D4Bridge.ShiftWindows
import XuGap.ActualOriginalFieldShift
import XuGap.ActualOriginalLocalityPlateau

/-! Native translation of an unbounded smooth-core action is induced
by translating each original field by the inverse scale. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
    (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)
    (F : ℕ → Module.End ℂ S.resolution.smooth) (R : OriginalRowModel S e he F)

def shiftArray (x : Momentum) :=
  fun i => S.shiftCore ((e i)⁻¹ • x) (F i)

def shiftModel (x : Momentum) :
    OriginalRowModel S e he (shiftArray e F x) :=
  actualOriginalRowModel_fromRawEq13 S e he (shiftArray e F x) R.degree
    (shifted_rows e he F R (fun i => (e i)⁻¹ • x))

theorem shift_native (x : Momentum) :
    (actualJointSpectrum U S e (fun i => (he i).le) he).shiftCore x ((actualRowRapid U S e he F R).linear _) =
      (actualRowRapid U S e he (shiftArray e F x) (shiftModel e he F R x)).linear _ := by
  let T := (actualJointSpectrum U S e (fun i => (he i).le) he)
  let A := shiftModel e he F R x
  let B := (actualRowRapid U S e he F R).linear T.resolution
  let C := (actualRowRapid U S e he (shiftArray e F x) A).linear T.resolution
  have aux (v : T.resolution.smooth) : C (T.translate x v) = T.translate x (B v) := by
    apply Subtype.ext
    exact actualOriginalField_shift U S e (fun i => (he i).le) he (splitPosition x)
      F (shiftArray e F x) (fun i => actualShiftCore_forward S (F i) ((e i)⁻¹ • x))
      R.bounds.1 R.bounds.2 A.bounds.1 A.bounds.2 R.degree A.degree R.rows A.rows v
  apply LinearMap.ext
  intro v
  change T.translate x (B (T.translate (-x) v)) = C v
  rw [← aux,show T.translate x (T.translate (-x) v) = v by
    simpa only [neg_neg] using T.translate_back (-x) v]

variable (D : ℕ → Module.End ℂ S.resolution.smooth) (B : OriginalRowModel S e he D)
  (ha : ∀ i (u v : S.resolution.smooth), ⟪(F i u:H),(v:H)⟫_ℂ = ⟪(u:H),(D i v:H)⟫_ℂ)

include ha in
theorem shift_formal (x : Momentum) (i : ℕ) (u v : S.resolution.smooth) :
    ⟪(shiftArray e F x i u:H),(v:H)⟫_ℂ = ⟪(u:H),(shiftArray e D x i v:H)⟫_ℂ :=
  actualShiftCore_formal S (F i) (D i) (ha i) _ _ _

#print axioms XuGap.NativeSchwartz.shiftArray
#print axioms XuGap.NativeSchwartz.shiftModel
#print axioms XuGap.NativeSchwartz.shift_native
#print axioms XuGap.NativeSchwartz.shift_formal
end XuGap.NativeSchwartz
