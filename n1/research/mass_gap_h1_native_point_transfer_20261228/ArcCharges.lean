import D4Bridge.DottedOnly

/-! Both columns of charge covariance continue on the field space. Only the dotted parameter changes at the endpoint. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {K : TensorBasis V} (D : TensorLaw P K)

variable {A : Module.End ℂ V} {M : Module.End ℂ WeylPair} (h : fieldArc R M A)

theorem q_entire {L : ℂ → Module.End ℂ WeylPair} (a : spinEntire L)
    {f : ℂ → V} (e : probeEntire f) (U : HookFrame V) (x : WeylPair) :
    probeEntire (fun z => U.q (L z x) (f z)) := by
  simp only [HookFrame.q,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
  exact ((e.linear _).smul (a x 0)).add ((e.linear _).smul (a x 1))

include h in
theorem fieldArc.left (i : Fin 2) (v : V) : A (F.Q i v) = F.Q i (A v) := by
  obtain ⟨L,N,g,U,a,b,e,f,x,y,p,r,rfl⟩ := h
  have q := (p (F.leftHook.q (spinUnit i) v)).unique
    (q_entire a (p v) F.leftHook (spinUnit i)) (fun t => by simp only [r,e,R.left])
  simpa only [x,Module.End.one_apply,HookFrame.q_unit] using congrFun q Complex.I

include h in
theorem fieldArc.right (z : WeylPair) (v : V) :
    A (F.rightHook.q z v) = F.rightHook.q (M z) (A v) := by
  obtain ⟨L,N,g,U,a,b,e,f,x,y,p,r,rfl⟩ := h
  have q := (p (F.rightHook.q z v)).unique
    (q_entire b (p v) F.rightHook z) (fun t => by simp only [r,f,R.right])
  simpa only [y] using congrFun q Complex.I

include h in
theorem fieldArc.scalar {v : V} (s : ∀ g, R.act g v = v) : A v = v := by
  obtain ⟨L,N,g,U,a,b,e,f,x,y,p,r,rfl⟩ := h
  have c : probeEntire (fun _ => v) := fun _ => differentiable_const _
  exact congrFun ((p v).unique c (fun t => by simp only [r,s])) Complex.I

#print axioms XuGap.NativeSchwartz.q_entire
#print axioms XuGap.NativeSchwartz.fieldArc.left
#print axioms XuGap.NativeSchwartz.fieldArc.right
#print axioms XuGap.NativeSchwartz.fieldArc.scalar
end XuGap.NativeSchwartz
