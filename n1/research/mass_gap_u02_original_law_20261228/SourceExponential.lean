import XuGap.MatrixFlow
import XuGap.SourceDerivative
import XuGap.JointAction
import XuGap.AuxiliaryOrder

/-!
# Exponentiated source identity for one Majorana field

The proof solves a scalar ODE for each entire ordered coefficient.
The infinitesimal law is evaluated on the moving rows at every time.
-/

noncomputable section
open Matrix NormedSpace
open scoped Matrix.L2OpNorm
namespace XuGap

variable {I : Type*} [Fintype I] [DecidableEq I] {k N : ℕ}

theorem slotWord_flow (o : I ≃ Fin N) (hn : 0 < N) (A T : CBlock I)
    (ha : Aᵀ = -A) (ht : Tᵀ*A + A*T = 0) (R : ℂ → Matrix (Fin k) I ℂ)
    (hd : ∀ t i j, HasDerivAt (fun z => R z i j) ((R t * T) i j) t) (t : ℂ) :
    slotWord o A (R t) = Complex.exp (t*T.trace) * slotWord o A (R 0) := by
  refine source_scalar_ode (fun z => slotWord o A (R z)) T.trace ?_ t
  intro z
  rw [← slotVariation_preserved o hn A ha (R z) T ht]
  exact slotWord_rows_derivative o hn A (hd z)

theorem slotWord_exponential (o : I ≃ Fin N) (hn : 0 < N) (A T : CBlock I)
    (ha : Aᵀ = -A) (ht : Tᵀ*A + A*T = 0) (B : Matrix (Fin k) I ℂ) (t : ℂ) :
    slotWord o A (flowingRows B T t) = Complex.exp (t*T.trace) * slotWord o A B := by
  simpa only [flowingRows_zero] using
    slotWord_flow o hn A T ha ht (flowingRows B T) (flowingRows_derivative B T) t

theorem slotWord_exponential_det (o : I ≃ Fin N) (hn : 0 < N) (T : CBlock I) (t : ℂ) :
    (exp ℂ (t • T)).det = Complex.exp (t*T.trace) := by
  have hd := slotWord_change o hn (0 : CBlock I) (exp ℂ (t • T)) (canonicalRows o)
  rw [mul_zero,zero_mul,canonicalRows_unit o hn,one_mul] at hd
  rw [← hd,← flowingRows,slotWord_exponential o hn _ T (by simp) (by simp),
    canonicalRows_unit o hn,mul_one]

end XuGap

#print axioms XuGap.slotWord_flow
#print axioms XuGap.slotWord_exponential
#print axioms XuGap.slotWord_exponential_det
