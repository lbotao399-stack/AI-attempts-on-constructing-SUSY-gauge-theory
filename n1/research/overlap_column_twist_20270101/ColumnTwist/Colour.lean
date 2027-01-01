import ColumnTwist.Deleting
import XuGap.ActualU1AdjointAlgebraU01

/-! Colour contractions in the adjoint triplet. Diagonal colour copies give the needed bilinear covariance without conjugating either letter. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01
namespace ColumnTwist

def weight (u : SU2) (p : Factor) (i : Fin 3) : ℂ := adjColor u p.2 i

def Invariant (C : Factor → Factor → ℂ) : Prop := ∀ (u : SU2) (p q : Factor),
  (∑ i, ∑ j, weight u p i * (weight u q j * C (p.1,i) (q.1,j))) = C p q

def copies (B : Letter → Letter → ℂ) (p q : Factor) : ℂ :=
  if p.2 = q.2 then B p.1 q.1 else 0

theorem orthogonal (u : SU2) (p q : Factor) :
    ∑ i, weight u p i * weight u q i = if p.2 = q.2 then 1 else 0 := by
  have h := congrFun (congrFun (XuGap.ActualU1AdjointAlgebraU01.adjoint_unitaryR u) p.2) q.2
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  change _ = weight u p i * star (adjColor u q.2 i : ℂ)
  rw [Complex.star_def,Complex.conj_ofReal]
  rfl

theorem invariant_copies (B : Letter → Letter → ℂ) : Invariant (copies B) := by
  intro u p q
  simp only [copies,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,orthogonal]
  split <;> simp

def rotateCut (C : Factor → Factor → ℂ) (u : SU2) (p : Factor) : Module.End ℂ Raw :=
  ∑ i, weight u p i • partialPair C (p.1,i)

end ColumnTwist

#print axioms ColumnTwist.orthogonal
#print axioms ColumnTwist.invariant_copies
