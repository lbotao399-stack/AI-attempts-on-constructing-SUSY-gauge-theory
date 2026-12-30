import SeaHopping.Trace

/-! In the eigenbasis of the Hermitian Wilson operator the commutator with every spectral function is an entrywise difference. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ}

def skew (C H : Op n) := C * H - H * C

def diagBand (d : Slot n → ℝ) : Op n := Matrix.diagonal (fun i => (d i:ℂ))

theorem entry_diff (C : Op n) (d : Slot n → ℝ) (i j : Slot n) :
    skew C (diagBand d) i j = C i j * (↑(d j - d i):ℂ) := by
  simp only [skew,diagBand,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Complex.ofReal_sub,mul_sub]
  rw [mul_comm (d i:ℂ)]

theorem in_basis (C V : Op n) (d : Slot n → ℝ) (hV : star V * V = 1) :
    star V * skew C (spec V d) * V = skew (star V * C * V) (diagBand d) := by
  change star V * (C * (V * diagBand d * star V) - V * diagBand d * star V * C) * V = _
  rw [show star V * (C * (V * diagBand d * star V) - V * diagBand d * star V * C) * V =
      star V*C*V*diagBand d*(star V*V) - (star V*V)*diagBand d*(star V*C*V) by
      noncomm_ring,hV,one_mul,mul_one]
  rfl

theorem pair_sum (C : Op n) (d e : Slot n → ℝ) :
    product (skew C (diagBand d)) (skew C (diagBand e)) =
      ∑ j, ∑ i, ((d j-d i)*(e j-e i))*‖C i j‖^2 := by
  simp only [trace_entries,entry_diff,real_entry]

theorem mass_sum (C : Op n) (d : Slot n → ℝ) :
    square (skew C (diagBand d)) = ∑ j, ∑ i, (d j-d i)^2*‖C i j‖^2 := by
  simp only [← product_self,pair_sum,← sq]

#print axioms XuGap.SeaHopping.skew
#print axioms XuGap.SeaHopping.diagBand
#print axioms XuGap.SeaHopping.entry_diff
#print axioms XuGap.SeaHopping.in_basis
#print axioms XuGap.SeaHopping.pair_sum
#print axioms XuGap.SeaHopping.mass_sum

end XuGap.SeaHopping
