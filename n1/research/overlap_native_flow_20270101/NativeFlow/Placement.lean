import NativeFlow.RawStart
import NativeFlow.NativeTurn

/-! A nonzero raw multiplier preserves the sample test. It propagates linearly into the entire native observation, including the common volume factor. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}
variable (H : History tr w d r q t N)

theorem homogeneous_test {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (T : Tests X Field)
    (B : Y →ₗ[ℂ] Responses X) (v u : Y) {c : ℂ} (e : c ≠ 0) :
    sampleTest T (c • B) d v u ↔ sampleTest T B d v u := by
  unfold sampleTest
  refine forall_congr' fun a => forall_congr' fun α => forall_congr' fun l =>
    forall_congr' fun _ => ?_
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Pi.smul_apply,Pi.smul_apply,
    map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm (phase l),mul_right_inj' e]

theorem start_test (tr : Trajectory) (q t : ℕ) (A : Start d) :
    startTest (place tr q t A) ↔ startTest A := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => ?_
  exact homogeneous_test A.level.tests (A.transfer d) _ _ (start_pos tr q t d)

def History.weighted : History tr w d r q t N :=
  {H with initial := place tr q t H.initial}

theorem History.tests :
    H.weighted.rotates ↔ H.rotates :=
  and_congr (start_test _ _ _ _) Iff.rfl

theorem History.factor_fit (v : Label) :
    H.weighted.fit v = initialFactor tr q t d • H.fit v := by
  change asRows d ((place tr q t H.initial).e d v) = _
  rw [placed_fit]
  exact (asRows d (V := Field)).map_smul _ _

theorem commute {X : Type} [AddCommGroup X] [Module ℂ X] (a b : ℂ) (x : X) :
    a • b • x = b • a • x := smul_comm a b x

theorem History.factor_output (v : Label) :
    H.weighted.native v = initialFactor tr q t d • H.native v := by
  rw [H.weighted.value,H.value,H.factor_fit,
    (path Unit H.weighted.after).symm.map_smul,commute ((mesh tr q ^ 4)⁻¹),
    (out tr w N H.weighted.terminal d).map_smul]
  rfl

end NativeFlow

#print axioms NativeFlow.homogeneous_test
#print axioms NativeFlow.start_test
#print axioms NativeFlow.History.tests
#print axioms NativeFlow.History.factor_fit
#print axioms NativeFlow.commute
#print axioms NativeFlow.History.factor_output
