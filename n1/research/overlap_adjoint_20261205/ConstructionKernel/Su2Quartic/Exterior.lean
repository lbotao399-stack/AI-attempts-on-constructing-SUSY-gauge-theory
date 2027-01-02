import Su2Quartic.Entries
import Su2Joint.Haar

/-! The whole exterior density after Haar integration, established by every linear coefficient reading. -/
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
variable [NeZero n] {β m : ℝ} {U : Config (n*3)}

theorem observable_row (β : ℝ) (hm : 0 ≤ m) (i : Slot n) :
    Observable (n*3) (Slot n) (fun U => gen (responseMatrix β m U i)) := by
  have he : (fun U : Config (n*3) => gen (responseMatrix β m U i)) =
      fun U => ∑ j : Slot n, responseMatrix β m U i j • gen ((1:Op n) j) := by
    funext U
    rw [gen_rows,Matrix.vecMul_one]
  rw [he]
  exact Observable.sum _ _ fun j _ => .mulScalar (entry_bounded β hm i j) (.const _)

theorem observable_response (β : ℝ) (hm : 0 ≤ m) (L : List (Slot n)) :
    Observable (n*3) (Slot n) (fun U => factors (responseMatrix β m U) L) := by
  induction L with
  | nil => exact .const 1
  | cons i L ih =>
    simp only [factors,List.map_cons,List.prod_cons]
    exact ((Observable.const 1).add (.mulScalar (bounded_continuous continuous_const)
      ((Observable.const (gen (Pi.single i 1))).product (observable_row β hm i)))).product ih

theorem image_one (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) :
    gaugeImage β m U 1 = (density β m U:ℂ) • Joint.weight (responseMatrix β m U) := by
  by_cases hg : gaugeDensity β U = 0
  · simp [gaugeImage,density,hg]
  rw [gaugeImage,dif_pos (active hg),density_real e hm,imagePolynomial,monomials,insertions,
    source_one,one_mul,responseMatrix,if_pos hg]

theorem density_bounded (n : ℕ) [NeZero n] (β m : ℝ) :
    Block.Bounded (n*3) (fun U => (density β m U:ℂ)) :=
  bounded_continuous (Complex.continuous_ofReal.comp (density_continuous n β m))

theorem image_observable (e : Even n) (hm : 0 ≤ m) (β : ℝ) :
    Observable (n*3) (Slot n) (fun U => gaugeImage β m U 1) := by
  simp_rw [image_one e hm]
  exact .mulScalar (density_bounded _ _ _) (observable_response β hm _)

/-- Exact full unnormalized coarse exterior polynomial over the original fiber. -/
def polynomial (e : Even n) (hm : 0 ≤ m) (β : ℝ) : Config n → Bra (Slot n) :=
  Joint.integrate (image_observable e hm β)

theorem polynomial_read (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (f : Ket (Slot n)) :
    f (polynomial e hm β V) =
      integrateFiber (fun U => (density β m U:ℂ) * f (Joint.weight (responseMatrix β m U))) V := by
  rw [polynomial,integrate_apply,integrateFiber]
  simp only [image_one e hm,map_smul,smul_eq_mul]

end XuGap.Su2Construction.Quartic
end
