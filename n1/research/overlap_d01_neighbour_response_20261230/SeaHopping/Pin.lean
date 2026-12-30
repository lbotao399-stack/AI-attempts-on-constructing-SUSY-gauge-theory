import SeaHopping.Neighbour

/-! A spin-site projector leaves colour untouched. It commutes with the entire link gauge group. -/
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

def pin (x : Site n) (l : Fin 4) : Op n :=
  Matrix.diagonal (fun j : Slot n => if j.1 = x ∧ j.2.1 = l then (1:ℂ) else 0)

theorem frame_support (g : Frames n) (j k : Slot n) (h : frame g j k ≠ 0) :
    j.1 = k.1 ∧ j.2.1 = k.2.1 := by
  by_cases hx : j.1 = k.1
  · refine ⟨hx,?_⟩
    by_contra hi
    exact h (by simp [frame,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
      Matrix.one_apply,hi])
  exact (h (by simp [frame,blockShift,Ne.symm hx])).elim

theorem turn_pin (x : Site n) (l : Fin 4) (g : Frames n) :
    turn g (pin x l) = pin x l := by
  have e : frame g * pin x l = pin x l * frame g := by
    ext j k
    rw [pin,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : frame g j k = 0
    · rw [h,zero_mul,mul_zero]
    obtain ⟨hx,hi⟩ := frame_support g j k h
    rw [hx,hi,mul_comm]
  change frame g * pin x l * star (frame g) = _
  rw [e,mul_assoc,cancel_right,mul_one]

theorem local_trace (x : Site n) (l : Fin 4) (A : Op n) :
    Matrix.trace (pin x l * A) = ∑ a : Fin 3, A (x,l,a) (x,l,a) := by
  change (∑ j : Site n × Fin 4 × Fin 3, (pin x l * A) j j) = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single l]
    · simp [pin,Matrix.diagonal_mul]
    · intro k _ h
      simp [pin,Matrix.diagonal_mul,h]
    · simp
  · intro y _ h
    simp [pin,Matrix.diagonal_mul,h]
  · simp

#print axioms XuGap.SeaHopping.pin
#print axioms XuGap.SeaHopping.frame_support
#print axioms XuGap.SeaHopping.turn_pin
#print axioms XuGap.SeaHopping.local_trace

end XuGap.SeaHopping
