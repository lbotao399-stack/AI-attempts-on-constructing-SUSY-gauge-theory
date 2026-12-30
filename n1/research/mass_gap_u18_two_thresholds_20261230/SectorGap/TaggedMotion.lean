import SectorGap.TaggedPoint

/-!
# Transport the spin action through the actual field equivalence

The charge phases have already been matched. The action on the
smooth Hilbert space, and hence the boost frame, is unchanged.
-/

noncomputable section
open XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Tagged.Labels

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ (Bool × V)} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} (L : Labels C)

theorem left (u : WeylPair) (v : L.space) :
    L.equiv (L.points.leftHook.q u v) = F.leftHook.q u (L.equiv v) := by
  simp only [HookFrame.q,spinEval,PointMultiplet.leftHook,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,L.Q]

theorem right (u : WeylPair) (v : L.space) :
    L.equiv (L.points.rightHook.q u v) = F.rightHook.q u (L.equiv v) := by
  simp only [HookFrame.q,spinEval,PointMultiplet.rightHook,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,L.bar]

theorem direction (v : L.space) (u w : WeylPair) :
    L.equiv (L.points.rightHook.direction v u w) =
      F.rightHook.direction (L.equiv v) u w := by
  simp only [HookFrame.direction,spinColumn,spinEval,PointMultiplet.rightHook,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,L.deriv]

theorem speed (v : L.space) (x : Spatial) :
    L.equiv (L.points.speed physicalUnit x v) =
      F.speed physicalUnit x (L.equiv v) := by
  have h := pauliRead_map L.equiv.toLinearMap
  simp only [PointMultiplet.speed,PointMultiplet.vector,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact (h j _).trans (by simp only [LinearEquiv.coe_coe,L.deriv])

theorem ray (u : WeylPair) :
    L.equiv (L.points.rayCurrent u) = F.rayCurrent u := by
  have coef : L.points.cX = F.cX := rfl
  simp only [PointMultiplet.rayCurrent,coef,onRay,HookFrame.currentForm,spinColumn,spinEval,
    PointMultiplet.rightHook,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,L.bar,L.current_label]

theorem pauli (j : Fin 4) :
    L.equiv (pauliRead j (fun k => L.points.J k.1 k.2)) =
      pauliRead j (fun k => F.J k.1 k.2) := by
  exact (pauliRead_map L.equiv.toLinearMap j _).trans
    (by simp only [LinearEquiv.coe_coe,L.current_label])

theorem oneForm (x : Momentum) (u : WeylPair) :
    L.equiv (L.points.oneForm x u) = F.oneForm x u := by
  have coef : L.points.cX = F.cX := rfl
  simp only [PointMultiplet.oneForm,coef,spinColumn,spinEval,LinearMap.coe_mk,
    AddHom.coe_mk,map_smul,map_add,L.bar,map_sum,L.pauli]

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

theorem axial (u d : WeylPair) :
    L.equiv (L.points.axialState (u,d)) = F.axialState (u,d) := by
  simp only [PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn,spinEval,
    LinearMap.id_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,L.current_label]

def rotation (Y : PointLorentz C B) : Λ →* Module.End ℂ L.space where
  toFun g := L.equiv.symm.toLinearMap.comp ((Y.act g).comp L.equiv.toLinearMap)
  map_one' := by
    ext v
    simp
  map_mul' := by
    intro g k
    ext v
    simp

theorem rotate (Y : PointLorentz C B) (g : Λ) (v : L.space) :
    L.equiv (L.rotation Y g v) = Y.act g (L.equiv v) :=
  L.equiv.apply_symm_apply _

def lorentz (Y : PointLorentz C B) : PointLorentz L.faithful B where
  act := L.rotation Y
  field := by
    intro g v a b
    rw [L.point,L.point,L.rotate]
    exact Y.field g _ a b
  axial := by
    intro g u d
    apply L.equiv.injective
    rw [L.rotate,L.axial,L.axial,Y.axial]
  left := by
    intro g u v
    apply L.equiv.injective
    rw [L.rotate,L.left,L.left,L.rotate,Y.left]
  right := by
    intro g u v
    apply L.equiv.injective
    rw [L.rotate,L.right,L.right,L.rotate,Y.right]
  charge := Y.charge

def liftSign {Y : PointLorentz C B} (P : PointParity Y) : Module.End ℂ L.space :=
  L.equiv.symm.toLinearMap.comp (P.sign.comp L.equiv.toLinearMap)

theorem sign_eq {Y : PointLorentz C B} (P : PointParity Y) (v : L.space) :
    L.equiv (L.liftSign P v) = P.sign (L.equiv v) := L.equiv.apply_symm_apply _

def grading {Y : PointLorentz C B} (P : PointParity Y) : PointParity (L.lorentz Y) where
  sign := L.liftSign P
  test := by
    intro f p v
    rw [L.smear,L.smear,L.sign_eq,P.test]
  label p v :=
    (ActualFreeLabelClosure.fromTagged Z.fields L.grade (R C) L.read).parity p
      (actualFaithfulRep Z L.operators L.anchors v)
  rotate := by
    intro g v
    apply L.equiv.injective
    change L.equiv (L.rotation Y g (L.liftSign P v)) = L.equiv (L.liftSign P (L.rotation Y g v))
    rw [L.rotate,L.sign_eq,L.sign_eq,L.rotate,P.rotate]

end SectorGap.Tagged.Labels

#print axioms SectorGap.Tagged.Labels.left
#print axioms SectorGap.Tagged.Labels.right
#print axioms SectorGap.Tagged.Labels.direction
#print axioms SectorGap.Tagged.Labels.speed
#print axioms SectorGap.Tagged.Labels.ray
#print axioms SectorGap.Tagged.Labels.pauli
#print axioms SectorGap.Tagged.Labels.oneForm
#print axioms SectorGap.Tagged.Labels.axial
#print axioms SectorGap.Tagged.Labels.rotate
#print axioms SectorGap.Tagged.Labels.sign_eq
#print axioms SectorGap.Tagged.Labels.lorentz
#print axioms SectorGap.Tagged.Labels.grading
