import XuGap.SpecialTensor
import XuGap.TensorBasis
import XuGap.SpinBrackets

/-! The field action is determined on pure tensors. Inverses are checked on these generators without topological assumptions. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (Y : SpecialTensor R) (B₀ : TensorBasis V)

structure DottedAction (N : Module.End ℂ WeylPair) (T : Module.End ℂ V) : Prop where
  left : ∀ i v, T (F.Q i v) = F.Q i (T v)
  right : ∀ d v, T (F.rightHook.q d v) = F.rightHook.q (N d) (T v)
  current : ∀ i d, T (F.rightHook.j i d) = F.rightHook.j i (N d)
  anomaly : T F.X = F.X
  adjoint : T F.Xstar = F.Xstar
  tensor : ∀ d, T (Y.table (dottedMonomial 4 d)) = Y.table (dottedMonomial 4 (N d))
  pure : ∀ k u d, T (B₀.inject k (spinPairPower _ _ u d)) =
    B₀.inject k (spinPairPower _ _ u (N d))

variable {Y B₀} {M N : Module.End ℂ WeylPair} {U T : Module.End ℂ V}

theorem DottedAction.mul (a : DottedAction Y B₀ M U) (b : DottedAction Y B₀ N T) :
    DottedAction Y B₀ (M*N) (U*T) where
  left i v := by rw [Module.End.mul_apply,b.left,a.left,Module.End.mul_apply]
  right d v := by simp only [Module.End.mul_apply,b.right,a.right]
  current i d := by simp only [Module.End.mul_apply,b.current,a.current]
  anomaly := by rw [Module.End.mul_apply,b.anomaly,a.anomaly]
  adjoint := by rw [Module.End.mul_apply,b.adjoint,a.adjoint]
  tensor d := by simp only [Module.End.mul_apply,b.tensor,a.tensor]
  pure k u d := by simp only [Module.End.mul_apply,b.pure,a.pure]

theorem DottedAction.identity (a : DottedAction Y B₀ M U) (h : ∀ x, M x = x) :
    U = 1 := by
  apply B₀.ext
  intro k x
  suffices U.comp (B₀.inject k) = B₀.inject k from LinearMap.congr_fun this x
  apply spinPair_ext
  intro u d
  rw [LinearMap.comp_apply,a.pure,h]

theorem DottedAction.equiv (a : DottedAction Y B₀ M U) (b : DottedAction Y B₀ N T)
    (h : ∀ x, M (N x) = x) (k : ∀ x, N (M x) = x) :
    ∃ e : V ≃ₗ[ℂ] V, DottedAction Y B₀ M e.toLinearMap := by
  have hu := (a.mul b).identity h
  have ht := (b.mul a).identity k
  let e : V ≃ₗ[ℂ] V := {
    toLinearMap := U
    invFun := T
    left_inv := fun x => LinearMap.congr_fun ht x
    right_inv := fun x => LinearMap.congr_fun hu x }
  exact ⟨e,a⟩

#print axioms XuGap.NativeSchwartz.DottedAction
#print axioms XuGap.NativeSchwartz.DottedAction.mul
#print axioms XuGap.NativeSchwartz.DottedAction.identity
#print axioms XuGap.NativeSchwartz.DottedAction.equiv
end XuGap.NativeSchwartz
