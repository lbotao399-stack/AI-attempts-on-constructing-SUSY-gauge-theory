import SoftRank.SmallRow
import XuGap.PhysicalContact
import XuGap.WardGramPhysical

/-! The two ordered rows give a sign-definite contact, including at zero Pfaffian. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
open Filter Topology
variable {u a : ℝ} {ξ : Slot n → ℂ}

def sensor (a u m : ℝ) (U : Config n) (z : Slot n → ℂ) :=
  ![(Real.sqrt a : ℂ) • star z, ((Real.sqrt a / u : ℝ):ℂ) • (z ᵥ* majoranaExtension U m)]

omit [NeZero n] in
theorem empty_then (v w : Slot n → ℂ) :
    extendTest (fun j : Fin 0 => Fin.elim0 j) v w = ![v,w] := by
  funext i
  fin_cases i <;> rfl

theorem readout (ha : 0 < a) (hg : gaugeDensity β U ≠ 0) (m u : ℝ) (z : Slot n → ℂ) :
    fieldWord U m 2 (sensor a u m U z) =
      ((a/u * len z^2:ℝ):ℂ) * vacuum U m := by
  have h := field_contact β m U hg (fun j : Fin 0 => Fin.elim0 j)
    ((Real.sqrt a : ℂ) • star z) (((Real.sqrt a/u:ℝ):ℂ) • z)
  rw [empty_then,Matrix.vecMul_smul,fieldWord_empty,smul_dotProduct,dotProduct_smul,
    row_inner,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,smul_eq_mul,smul_eq_mul] at h
  rw [sensor,majoranaExtension_eq_actual β _ _ (actual_slack_admitted β _ hg),h]
  congr 1
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by
    rw [← mul_assoc,div_mul_eq_mul_div,← sq,Real.sq_sqrt ha.le])

theorem weighted (e : Even n) (hm : 0 ≤ m) (ha : 0 < a)
    (β u : ℝ) (U : Config n) (z : Slot n → ℂ) :
    (gaugeDensity β U:ℂ) * fieldWord U m 2 (sensor a u m U z) =
      ((a/u * (basicWeight β m U * len z^2):ℝ):ℂ) := by
  by_cases hg : gaugeDensity β U = 0
  · simp [hg,basicWeight]
  rw [readout ha hg,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    ← from_zero (by decide : 0 < 4),zero_cast β U m e hm (by decide : 0 < 4)]
  ring

#print axioms SoftRank.sensor
#print axioms SoftRank.empty_then
#print axioms SoftRank.readout
#print axioms SoftRank.weighted

end SoftRank
end
