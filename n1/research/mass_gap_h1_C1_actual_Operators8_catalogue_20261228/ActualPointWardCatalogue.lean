import XuGap.ActualCompactWardCatalogue
import XuGap.PointMultiplet
noncomputable section
open Set
open scoped ComplexConjugate
namespace XuGap
variable {H ι V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] {R:UnitResolution H} (F:ContinuumFields R ι)
 (P:PointMultiplet F.susy V SpaceTest)
/-- Common physical field indexing, preserving each actual compact test.
This is the same-field identification of the declared all-field multiplet; it is not an
assumption that arbitrary smooth operators have local variations. -/
structure ActualPointCompactRegistration where
  point : ι→V
  label : Bool→V→ι
  parity_label : ∀ p v,F.parity (label p v)=p
  read : ∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    P.smear f (F.parity i) (point i)=(F.smear i f).act
  realize : ∀ p v (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    (F.smear (label p v) f).act=P.smear f p v
omit [CompleteSpace H] in
theorem actualGradedAction_gradedDiff (Q A:Module.End ℂ R.smooth) (p:Bool):
    gradedAction Q p A=gradedDiff Q A p:=by cases p <;> rfl
theorem actualDescentPhase_ne_zero :descentPhase≠0:=Complex.exp_ne_zero _
def actualCatalogue_fromPoint (K:ActualPointCompactRegistration F P):ActualCompactWardCatalogue F where
  q a i:=Finsupp.single (K.label (!F.parity i) (P.Q a (K.point i))) descentPhase⁻¹
  bar a i:=Finsupp.single (K.label (!F.parity i) (P.bar a (K.point i))) descentPhase⁻¹
  qParity a i j hj:=by
    have h:j=K.label (!F.parity i) (P.Q a (K.point i)):=by
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    rw [h,K.parity_label]
  barParity a i j hj:=by
    have h:j=K.label (!F.parity i) (P.bar a (K.point i)):=by
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    rw [h,K.parity_label]
  qRead a i f hf:=by
    rw [Finsupp.sum_single_index (by simp),K.realize _ _ f hf,P.hQ,Bool.not_not,K.read _ _ hf,
      Superalgebra.undotted,rotatedAction,LinearMap.smul_apply,actualGradedAction_gradedDiff,smul_smul,
      inv_mul_cancel₀ actualDescentPhase_ne_zero,one_smul]
  barRead a i f hf:=by
    rw [Finsupp.sum_single_index (by simp),K.realize _ _ f hf,P.hbar,Bool.not_not,K.read _ _ hf,
      Superalgebra.dotted,rotatedAction,LinearMap.smul_apply,actualGradedAction_gradedDiff,smul_smul,
      inv_mul_cancel₀ actualDescentPhase_ne_zero,one_smul]
#print axioms XuGap.actualGradedAction_gradedDiff
#print axioms XuGap.actualDescentPhase_ne_zero
#print axioms XuGap.actualCatalogue_fromPoint
end XuGap
