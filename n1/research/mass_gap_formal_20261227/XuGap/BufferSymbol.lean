import XuGap.DampSymbol
import XuGap.StrongMoments

/-!
# A fixed positive Euclidean time buffer and its inverse on each finite band

The harmless continuation on negative energies keeps the functions
bounded on the whole symbol space. The joint spectrum is in the future cone.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

def bufferSymbol (p : FourMomentum) : ℂ := Real.exp (-max p.1 0)

def undoBuffer (e : ℝ) (p : FourMomentum) : ℂ :=
  (Real.exp (min (max p.1 0) (max e 0)) : ℂ) * energySymbol e p

theorem bufferSymbol_norm (p : FourMomentum) :
    ‖bufferSymbol p‖ = Real.exp (-max p.1 0) := by
  rw [bufferSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem bufferSymbol_bounded : BoundedSymbol bufferSymbol := by
  refine ⟨by unfold bufferSymbol; fun_prop,1,fun p => ?_⟩
  rw [bufferSymbol_norm, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (le_max_right _ _)

theorem undoBuffer_bounded (e : ℝ) : BoundedSymbol (undoBuffer e) := by
  refine ⟨Measurable.mul (by fun_prop) (energySymbol_bounded e).1,
    Real.exp (max e 0),fun p => ?_⟩
  rw [undoBuffer,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (energySymbol_unit _ _)).trans
    (Real.exp_le_exp.mpr (min_le_right _ _))

def JointSpectrum.buffer := S.read bufferSymbol

theorem JointSpectrum.buffer_undo (e : ℝ) :
    S.buffer * S.read (undoBuffer e) = S.cut e := by
  rw [buffer,← S.mul bufferSymbol_bounded (undoBuffer_bounded e),cut]
  congr 1
  funext p
  by_cases h : p.1 ≤ e
  · rw [bufferSymbol,undoBuffer,min_eq_left (max_le_max h le_rfl),← mul_assoc,
      ← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  simp [undoBuffer,energySymbol,h]

#print axioms XuGap.bufferSymbol_norm
#print axioms XuGap.bufferSymbol_bounded
#print axioms XuGap.undoBuffer_bounded
#print axioms XuGap.JointSpectrum.buffer_undo

end XuGap
