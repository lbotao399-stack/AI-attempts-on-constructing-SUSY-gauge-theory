import SelectedSector.Intertwine
import SelectedSector.Generation

/-! A pure right transformation on the original field space.
It simultaneously preserves all undotted charges, moves the
dotted charges, the current, special tensor and all pure powers,
and fixes every Lorentz scalar. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1600000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {Z : ContinuumSector S L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace L] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {D : TensorBasis V}

structure RightFrame (Y : SpecialTensor R) (D : TensorBasis V) (A : Module.End ℂ WeylPair) where
  e : V ≃ₗ[ℂ] V
  fixed : ∀ v, (∀ g, R.act g v = v) → e v = v
  left : ∀ j v, e (F.Q j v) = F.Q j (e v)
  right : ∀ z v, e (F.rightHook.q z v) = F.rightHook.q (A z) (e v)
  current : ∀ j z, e (F.rightHook.j j z) = F.rightHook.j j (A z)
  quartic : ∀ z, e (Y.table (dottedMonomial 4 z)) = Y.table (dottedMonomial 4 (A z))
  pure : ∀ k a d, e (D.inject k (spinPairPower _ _ a d)) =
    D.inject k (spinPairPower _ _ a (A d))

variable {Y : SpecialTensor R} {A A' : Module.End ℂ WeylPair}

theorem RightFrame.unique (a b : RightFrame Y D A) : a.e = b.e := by
  apply LinearEquiv.toLinearMap_injective
  apply D.ext
  intro k x
  have he : (a.e.toLinearMap.comp (D.inject k)) = (b.e.toLinearMap.comp (D.inject k)) := by
    apply spinPair_ext
    intro u d
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,a.pure,b.pure]
  exact LinearMap.congr_fun he x

def RightFrame.product (a : RightFrame Y D A) (b : RightFrame Y D A') :
    RightFrame Y D (A*A') where
  e := b.e.trans a.e
  fixed v hv := by rw [LinearEquiv.trans_apply,b.fixed v hv,a.fixed v hv]
  left j v := by simp only [LinearEquiv.trans_apply,b.left,a.left]
  right z v := by simp only [LinearEquiv.trans_apply,b.right,a.right,Module.End.mul_apply]
  current j z := by simp only [LinearEquiv.trans_apply,b.current,a.current,Module.End.mul_apply]
  quartic z := by simp only [LinearEquiv.trans_apply,b.quartic,a.quartic,Module.End.mul_apply]
  pure k u d := by simp only [LinearEquiv.trans_apply,b.pure,a.pure,Module.End.mul_apply]

def RightFrame.shear (T : TensorLaw P D) (Y : SpecialTensor R) (i : Bool) (t : ℂ) :
    RightFrame Y D (elementary i t) where
  e := right_turn T i t
  fixed v hv := continued_fixed T i v hv 0 t
  left j v := by
    have h := continued_left T i (spinUnit j) v 0 t
    rw [elementary_zero,Module.End.one_apply,HookFrame.q_unit] at h
    exact h
  right z v := continued_right T i z v 0 t
  current j z := by
    have h := continued_current T i (spinUnit j) z 0 t
    rw [elementary_zero,Module.End.one_apply,PointMultiplet.axial_eval,
      PointMultiplet.axial_eval] at h
    have e (a : Fin 2 → V) : spinEval (spinUnit j) a = a j := spinColumn_unit a j
    rw [e,e] at h
    exact h
  quartic z := continued_tensor T i Y z 0 t
  pure k u d := by
    have h := continued_pure T i k u d 0 t
    rw [elementary_zero,Module.End.one_apply] at h
    exact h

def RightFrame.build (T : TensorLaw P D) (Y : SpecialTensor R) (h : unitSpin A) :
    RightFrame Y D A :=
  Classical.choice (elementary_generate (p:=fun A => Nonempty (RightFrame Y D A))
    (fun i z => ⟨shear T Y i z⟩)
    (fun _ _ a b => ⟨(Classical.choice a).product (Classical.choice b)⟩) h)

def RightFrame.inverse (T : TensorLaw P D) (Y : SpecialTensor R) {u : WeylPair}
    (hu : spinRay u 0 = 1) : RightFrame Y D (nativeInverseDottedFrame u) :=
  build T Y (inverse_det hu)

#print axioms XuGap.SelectedSector.RightFrame
#print axioms XuGap.SelectedSector.RightFrame.unique
#print axioms XuGap.SelectedSector.RightFrame.product
#print axioms XuGap.SelectedSector.RightFrame.shear
#print axioms XuGap.SelectedSector.RightFrame.build
#print axioms XuGap.SelectedSector.RightFrame.inverse
end XuGap.SelectedSector
