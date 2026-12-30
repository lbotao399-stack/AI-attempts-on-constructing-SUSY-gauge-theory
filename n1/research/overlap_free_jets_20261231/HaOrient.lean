import WvProducts
import XuGap.ActualU1SourceWellDefinedU01

/-!
# The adjoint matrix in the prescribed colour basis preserves the oriented volume
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
open LatticeDag.Symmetry

def triad (A : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :=
  ∑ i : Fin 3, A i j • colorBasis i

def colourMat (j a b c : ℂ) : Mat2 := !![c*j,a*j+b;a*j-b,-(c*j)]

theorem triad_apply (A : Mat3) (j : Fin 3) :
    triad A j = colourMat Complex.I (A 0 j) (A 1 j) (A 2 j) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [triad,Fin.sum_univ_three,colourMat,sub_eq_add_neg]

theorem volume_poly (i a b c d e f g h k : ℂ) :
    Matrix.trace (colourMat i a b c * colourMat i d e f * colourMat i g h k) =
    -2*i^2*(a*e*k - a*h*f - d*b*k + d*h*c + g*b*f - g*e*c) := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply,Fin.sum_univ_two,colourMat]
  ring1

theorem volume_det (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (triad A 0 * triad A 1 * triad A 2) = 2 * A.det := by
  rw [triad_apply,triad_apply,triad_apply,volume_poly,Matrix.det_fin_three,Complex.I_sq]
  ring

theorem volume_adjoint (u : SU2) : (adMatrix u).det = 1 := by
  have f (j : Fin 3) : triad (adMatrix u) j = fundamental u * colorBasis j * star (fundamental u) :=
    (adjoint_expand u j).symm
  have a (P Q : Mat2) : (fundamental u * P * star (fundamental u)) *
      (fundamental u * Q * star (fundamental u)) = fundamental u * (P * Q) * star (fundamental u) := by
    rw [show (fundamental u * P * star (fundamental u)) *
      (fundamental u * Q * star (fundamental u)) =
      fundamental u * P * (star (fundamental u) * fundamental u) * Q * star (fundamental u)
      by simp only [mul_assoc],fund_unitaryL,mul_one,mul_assoc (fundamental u) P Q]
  have h := volume_det (adMatrix u)
  rw [f,f,f,a,a,Matrix.trace_mul_comm,← mul_assoc,fund_unitaryL,one_mul] at h
  have t : Matrix.trace (colorBasis 0 * colorBasis 1 * colorBasis 2) = 2 := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]
    ring
  rw [t] at h
  exact mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num) (by rw [mul_one];exact h.symm)

def adjointReal (u : SU2) : Matrix (Fin 3) (Fin 3) ℝ := fun a b => adjColor u a b

theorem proper (u : SU2) : (adjointReal u).transpose ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff,Matrix.mem_orthogonalGroup_iff,Matrix.det_transpose]
  constructor
  · ext i j
    apply Complex.ofReal_injective
    have h := congrArg (fun A : Mat3 => A i j) (adjoint_unitaryL u)
    simpa [adjointReal,Matrix.mul_apply,Matrix.star_apply,adMatrix,Matrix.one_apply,apply_ite Complex.ofReal] using h
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_one,← Complex.ofRealHom_eq_coe, RingHom.map_det]
    exact volume_adjoint u

#print axioms LinearJets.triad
#print axioms LinearJets.colourMat
#print axioms LinearJets.triad_apply
#print axioms LinearJets.volume_poly
#print axioms LinearJets.volume_det
#print axioms LinearJets.volume_adjoint
#print axioms LinearJets.adjointReal
#print axioms LinearJets.proper
end LinearJets
