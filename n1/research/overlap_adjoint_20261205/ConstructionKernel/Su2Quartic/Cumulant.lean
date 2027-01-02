import Su2Quartic.Expectation
import Su2Quartic.Removal
import Su2Quartic.Pairing

/-! Remove the conditional quadratic exactly in the full exterior algebra and identify every linear reading. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {V : Config n}

def quadratic (β m : ℝ) (V : Config n) : Op n :=
  Matrix.of fun i j => expectation β m V (fun U => responseMatrix β m U i j)

theorem quadratic_skew (β m : ℝ) (V : Config n) :
    (quadratic β m V)ᵀ = -quadratic β m V := by
  ext i j
  change expectation β m V (fun U => responseMatrix β m U j i) =
    -expectation β m V (fun U => responseMatrix β m U i j)
  rw [← expect_neg]
  congr 1
  funext U
  exact congrArg (fun A => A i j) (response_skew β m U)

def normalized (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) : Bra (Slot n) :=
  (partition β m V:ℂ)⁻¹ • polynomial e hm β V

def connected (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) : Bra (Slot n) :=
  Joint.weight (-quadratic β m V) * normalized e hm β V

theorem normalized_read (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n)
    (f : Ket (Slot n)) :
    f (normalized e hm β V) =
      expectation β m V (fun U => f (Joint.weight (responseMatrix β m U))) := by
  rw [normalized,map_smul,smul_eq_mul,polynomial_read,expectation,div_eq_inv_mul]

theorem connected_read (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n)
    (f : Ket (Slot n)) :
    f (connected e hm β V) =
      expectation β m V (fun U => f (Joint.weight (responseMatrix β m U - quadratic β m V))) := by
  let g := f.comp (LinearMap.mulLeft ℂ (Joint.weight (-quadratic β m V)))
  change g (normalized e hm β V) = _
  rw [normalized_read]
  congr 1
  funext U
  exact congrArg f (remove_quadratic _ _)

theorem connected_restore (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    Joint.weight (quadratic β m V) * connected e hm β V = normalized e hm β V := by
  have h (L : List (Slot n)) : factors 0 L = 1 := by
    induction L with
    | nil => simp [factors]
    | cons i L ih =>
      rw [show factors 0 (i::L) = (1 + Joint.term 0 i) * factors 0 L by simp [factors],ih]
      simp [Joint.term,gen,show (0:Op n) i = 0 from rfl]
  rw [connected,← mul_assoc,Joint.weight,Joint.weight,factors_product,add_neg_cancel,h,one_mul]

theorem centered_skew (β m : ℝ) (V : Config n) (U : Config (n*3)) :
    (responseMatrix β m U - quadratic β m V)ᵀ = -(responseMatrix β m U - quadratic β m V) := by
  rw [Matrix.transpose_sub,response_skew,quadratic_skew,neg_sub_neg,neg_sub]

end XuGap.Su2Construction.Quartic
end
