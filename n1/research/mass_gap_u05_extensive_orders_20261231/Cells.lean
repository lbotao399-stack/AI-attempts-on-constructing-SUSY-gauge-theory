import LinkVolume.Cap

/-! Half-open coordinate cells. The floor at the right endpoint is included in the finite index type. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}

def bins (δ : ℝ) := ⌊16/δ⌋₊ + 1

theorem bins_bound (p : 0 < δ) (d : δ ≤ 1) : (bins δ:ℝ) ≤ 17 / δ := by
  have a := Nat.floor_le (show 0 ≤ 16/δ by positivity)
  unfold bins
  push_cast
  apply (add_le_add a le_rfl).trans
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) p.le

def cell (p : 0 < δ) (u : SU2) (i : Fin 3) : Fin (bins δ) :=
  ⟨⌊(vec3 u i+1)*8/δ⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (vec_bounded u i)).2]) p.le))⟩

theorem cell_gap (p : 0 < δ) (i : Fin 3) (h : cell p u i = cell p v i) :
    vec3 u i - vec3 v i ≤ δ/8 := by
  have e : ⌊(vec3 u i+1)*8/δ⌋₊ = ⌊(vec3 v i+1)*8/δ⌋₊ := congrArg Fin.val h
  have a := Nat.lt_floor_add_one ((vec3 u i+1)*8/δ)
  rw [e] at a
  have b := Nat.floor_le (show 0 ≤ (vec3 v i+1)*8/δ from
    div_nonneg (mul_nonneg (by linarith [(abs_le.mp (vec_bounded v i)).1]) (by norm_num)) p.le)
  have g := a.trans_le (add_le_add b le_rfl)
  field_simp at g
  linarith [(div_lt_div_iff_of_pos_right p).mp g]

theorem cell_width (p : 0 < δ) (h : cell p u = cell p v) (i : Fin 3) :
    |vec3 u i - vec3 v i| ≤ δ/8 := by
  exact abs_le.mpr ⟨by linarith [cell_gap p i (congrFun h.symm i)],cell_gap p i (congrFun h i)⟩

#print axioms LinkVolume.bins
#print axioms LinkVolume.bins_bound
#print axioms LinkVolume.cell
#print axioms LinkVolume.cell_gap
#print axioms LinkVolume.cell_width

end LinkVolume
end
