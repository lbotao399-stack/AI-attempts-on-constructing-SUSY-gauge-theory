import BoundaryWords.Finish
import LatticeMove.ReflectOp

/-! The contact transform for the field rows has the transposed factor on the right. This sign uses the specified Majorana representation. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}
open LatticeDag XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU2SpinReality

theorem contact_spin (μ : Fin 4) : Γ μ * chargeSpin * (Γ μ)ᵀ = -chargeSpin.map star := by
  have h : ∀ μ i j : Fin 4, ∑ b, (∑ a, Symmetry.spinTable μ i a * chargeTable a b) *
      Symmetry.spinTable μ j b = -star (chargeTable i j) := by decide
  ext i j
  have e := congrArg GaussianInt.toComplex (h μ i j)
  simp only [map_sum,map_mul,map_neg,GaussianInt.toComplex_star,← Symmetry.spin_table,
    ← charge_table] at e
  simp only [Matrix.mul_apply] at e
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply,Matrix.neg_apply,Γ]
  exact e

theorem reflect_lift (μ : Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    siteMat (n:=n) μ * liftSpin (M.map star) * siteMat μ = (liftSpin M).map star := by
  rw [← Q_lift μ M,Q_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,siteMat_sq,one_mul,
    Matrix.mul_assoc,siteMat_sq,mul_one]

theorem contact_conjugate (μ : Fin 4) :
    mirT (n:=n) μ * charge * (mirT μ)ᵀ = -charge.map star := by
  rw [mirT,Matrix.transpose_mul,siteMat_transpose,liftSpin_transpose,charge]
  rw [show siteMat (n:=n) μ * liftSpin (Γ μ) * liftSpin chargeSpin *
      (liftSpin (Γ μ)ᵀ * siteMat μ) =
      siteMat μ * (liftSpin (Γ μ) * liftSpin chargeSpin * liftSpin (Γ μ)ᵀ) * siteMat μ by
        simp only [Matrix.mul_assoc]]
  rw [liftSpin_mul,liftSpin_mul,contact_spin,liftSpin_neg,mul_neg,neg_mul,reflect_lift]

#print axioms BoundaryWords.contact_spin
#print axioms BoundaryWords.reflect_lift
#print axioms BoundaryWords.contact_conjugate

end BoundaryWords
end
