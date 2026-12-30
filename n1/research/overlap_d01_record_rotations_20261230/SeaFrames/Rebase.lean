import SeaFrames.Ends
import SeaFrames.Sign

/-! Change the second root by multiplying its actual Borel row by the sign of one open transport. Control is unchanged, even pointwise at ties. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

def reroot (p : Walk x y) (a b : Fin 3) (w : Family s) : Family s :=
  fun U => flag p a b U • w U

theorem new_root (hw : Rooted (x,a) w) : Rooted (y,b) (reroot p a b w) := by
  intro t U
  rw [reroot, flag_twist, hw t U, reroot, pull_scale, smul_smul, smul_smul]
  congr 1
  calc
    _ = tone t (y,b) * flag p a b U * (tone t (x,a) * tone t (x,a)) := by ring
    _ = _ := by rw [tone_cancel, mul_one]

theorem controlled_root (hw : Controlled s w B) : Controlled s (reroot p a b w) B := by
  refine ⟨(flag_meas p a b).smul hw.meas,fun U hu => ?_⟩
  rw [reroot, col_scale, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (arrow_bound _)).trans (hw.bound U hu)

include hs in
theorem reroot_charge (f w : Family s) (U : Field s) (c : ℝ) :
    chargeAt s f (pairedFamily s (reroot p a b w)) U c =
      star (flag p a b U) * chargeAt s f (pairedFamily s w) U c := by
  rw [charge_formula hs, charge_formula hs]
  unfold piece pairedFamily reroot
  rw [← as_line, ← as_line]
  have k := scaled_pair (heightProjection U c * center U s.mass) (f U) (w U) 1 (flag p a b U)
  rw [one_smul, one_mul] at k
  rw [k,mul_left_comm]

#print axioms XuGap.SeaFrames.reroot
#print axioms XuGap.SeaFrames.new_root
#print axioms XuGap.SeaFrames.controlled_root
#print axioms XuGap.SeaFrames.reroot_charge

end XuGap.SeaFrames
