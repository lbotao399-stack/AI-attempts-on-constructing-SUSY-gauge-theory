import XuGap.SpinMultiplet

/-!
# The actual dotted tensor in the rotated curl equation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} {g : Λ}

omit [MeasurableSpace Λ] in
theorem PointMultiplet.axial_slots_read (F : PointMultiplet Z.fields.susy V τ) (x z : WeylPair) :
    F.axialState (x,z) = spinEval x (fun k => F.rightHook.j k z) := by
  simp only [axialState,axialForm,spinColumn,HookFrame.j,rightHook,spinEval,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply]

theorem dottedMap_unit (M : Module.End ℂ WeylPair) (i : Fin 2) :
    dottedMap M (spinUnit i) = conj (M (spinUnit i)) := by
  have e : conj (spinUnit i) = spinUnit i := by
    funext k
    simp [spinUnit,Pi.single_apply]
  exact congrArg (fun x => conj (M x)) e

theorem SpinMultiplet.rotated (h : B.matrix g (spinUnit 0) = u)
    (k : B.matrix g (spinUnit 1) = spinPartner u) :
    CurrentTurn F u (A.act g) := by
  have e (i : Fin 2) (f : V) : A.act g (F.bar i f) =
      F.rightHook.q (conj (B.matrix g (spinUnit i))) (A.act g f) := by
    have t := A.right g (spinUnit i) f
    have q : F.rightHook.q (spinUnit i) = F.bar i := spinColumn_unit F.bar i
    rw [q,dottedMap_unit] at t
    exact t
  have j (i : Fin 2) : A.act g (F.J i 0) =
      spinEval (B.matrix g (spinUnit i)) (fun k => F.rightHook.j k (conj u)) := by
    have t := A.axial g (spinUnit i,spinUnit 0)
    have m : F.axialState (spinUnit i,spinUnit 0) = F.J i 0 := by
      rw [PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn_unit,spinColumn_unit]
      rfl
    rw [m,SpinKinematics.row,dottedMap_unit,h,F.axial_slots_read] at t
    exact t
  have d (i : Fin 2) (f : V) : A.act g (F.deriv i 0 f) =
      F.rightHook.direction (A.act g f) (B.matrix g (spinUnit i)) (conj u) := by
    have t := A.derivative g (spinUnit i) (spinUnit 0) f
    rw [HookFrame.direction_unit,HookFrame.slot_p,dottedMap_unit,h] at t
    exact t
  refine ⟨?_,fun f => ?_,fun f => ?_,?_,?_,fun f => ?_,fun f => ?_⟩
  · rw [A.exceptional]
    exact (A.tensor_even _).1
  · rw [e,h]
  · rw [e,k,spinPartner_conj]
  · rw [j,h]
  · rw [j,k]
  · rw [d,h]
  · rw [d,k]

theorem SpinKinematics.columns (B : SpinKinematics Z.action) (hu : spinRay u 0 = 1) :
    ∃ g, B.matrix g (spinUnit 0) = u ∧ B.matrix g (spinUnit 1) = spinPartner u := by
  let M : Module.End ℂ WeylPair := spinColumn ![u,spinPartner u]
  have e : M (spinUnit 0) = u := spinColumn_unit ![u,spinPartner u] 0
  have k : M (spinUnit 1) = spinPartner u := spinColumn_unit ![u,spinPartner u] 1
  obtain ⟨g,h⟩ := B.full M (by rw [unitSpin,e,k,mul_comm (spinPartner u 0),spinPartner_det hu])
  exact ⟨g,h ▸ e,h ▸ k⟩

include A in
theorem SpinMultiplet.curl (hu : spinRay u 0 = 1) :
    SpecialCurl F (conj u) (spinPartner (conj u)) (R (dottedQuartic u)) := by
  obtain ⟨g,h,k⟩ := B.columns hu
  have d := (A.rotated h k).special hu C.anomaly_nonzero
  rwa [A.exceptional,h] at d

#print axioms XuGap.PointMultiplet.axial_slots_read
#print axioms XuGap.dottedMap_unit
#print axioms XuGap.SpinMultiplet.rotated
#print axioms XuGap.SpinKinematics.columns
#print axioms XuGap.SpinMultiplet.curl

end XuGap
