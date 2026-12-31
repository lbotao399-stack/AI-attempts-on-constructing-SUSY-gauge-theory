import LinkVolume.TinyDisk

/-! The extra volume power absorbs the second copy of the partition ratio. One cutoff works simultaneously for every accuracy order. -/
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
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}
variable {f : ℕ → ℕ}
open XuGap.OriginalMeasure
variable {z : ℂ} {S : Config n → Op n}
open LatticeDag.Compact LatticeDag.Exchange
variable {P : Config n → Obs n} {B₀ : ℝ}

def margin (tr : Trajectory) (i N l : ℕ) := tr.a N^(38*sites tr i N + (l+2))

theorem margin_eq (tr : Trajectory) (i N l : ℕ) :
    margin tr i N l = tiny tr i N (19*sites tr i N + (l+1)) := by
  unfold margin tiny
  congr 1
  omega

theorem margin_loss (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l, 6*expense tr i N *
      (expense tr i N * loss (drift (tr.size i N) 1 (margin tr i N l))) ≤ tr.a N^l := by
  filter_upwards [expense_only tr i,tiny_loss tr i,
    tr.a_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with N g e s
  intro l
  rw [margin_eq]
  have r := expense_nn tr i N
  have a := tr.a_pos N
  have b := scale_pos tr N
  apply (mul_le_mul_of_nonneg_left (e _) (show 0 ≤ 6*expense tr i N by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g (by norm_num))
    (by positivity)).trans
  rw [pow_add,pow_succ' (tr.a N) l,mul_assoc,← mul_assoc (_ ^ _) (_ ^ _),← pow_mul,scale,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ a.ne'),one_mul,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by linarith [show tr.a N < 1/6 from s])

#print axioms LinkVolume.margin
#print axioms LinkVolume.margin_eq
#print axioms LinkVolume.margin_loss

end LinkVolume
end
