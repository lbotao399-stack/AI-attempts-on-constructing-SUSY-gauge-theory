import MeshPath
import PrefixMoment

/-! # Mass coefficients through a fixed order suffice at every retained level -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
open YM.CF.Vale YM.CF.Vale.Grace
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
open scoped Topology ComplexOrder


variable {J : Robes N V W} {q : Chi} {k : ℕ}

theorem mesh_prefix_ratio (H : MeshPath J q m k) {i : ℕ} (hi : i ≤ k) {n : ℕ}
    (x : Fin n → Paper.Lattice (cell m B R.L k)) (l : Fin n → Paper.Field)
    (Z : Matrix Paper.Field Paper.Field ℂ) :
    orbitNorm (downMark U (mesh m R.L)
      (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j))
      K.top.clip H.b H.t k i (ConnectedCutoff.column x l Z)) / ‖orbitValue (H.v i)‖ ≤
      (∏ j, ∑ a, ‖Z (l j) a‖ * minorFieldFactor 1 a) *
        ((∑ r ∈ Finset.range (4*n+1), massCoeff (opposite (cell m B R.L k))
          (sharpLaw (cell m B R.L k) K.top.clip H.b H.t.threshold) r) /
         massPartition (opposite (cell m B R.L k))
          (sharpLaw (cell m B R.L k) K.top.clip H.b H.t.threshold) 0) := by
  have ht : H.t.threshold ≤ 1/2000 :=
    ((H.regular.trans H.room).trans J.hr.le).trans (by linarith only [U.baseY.2.1])
  have h0 := sharpLaw_vacuum (cell m B R.L k) K.top.clip H.b _ H.t.threshold_pos ht
  refine le_trans (div_le_div_of_nonneg_right
    (orbit_variation U (mesh m R.L) (fun j => meshStep J q H.S H.X j (H.β j) (H.Q j))
      K.top.clip H.b H.t k (H.roof k) H.regular H.room J.hr.le (J.gran.trans (H.size k))
      (fun j _ => meshStep_contracts J q H.S H.X H.roof H.size H.pose j (H.β j) (H.Q j))
      hi (column_tame x l Z)) (norm_nonneg _)) ?_
  have hp := mesh_positive J q H.S H.X H.roof H.size H.pose H.Q H.β H.b H.t H.regular
    H.room H.v H.bare H.recur hi
  rw [hp.2.1,Complex.norm_real,Real.norm_of_nonneg h0.le,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h0.le
  exact (orbitMark_norm_integral U K.top.clip H.b (H.roof k) H.regular H.room J.hr.le
    (J.gran.trans (H.size k)) (column_tame x l Z)).trans_le
      (moment_mass_prefix _ (sharpLaw_regular _ K.top.clip H.b _ ht) x l Z)

end
end Paper.Occupied
