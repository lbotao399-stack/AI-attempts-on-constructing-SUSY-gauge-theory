import D4Bridge.ArcCharges

/-! The axial current and the normalized quartic use the same endpoint as the charge columns. The inverse is constructed on the same algebraic field space. -/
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

omit [MeasurableSpace Λ] in
theorem axial_entire {L N : ℂ → Module.End ℂ WeylPair}
    (a : spinEntire L) (b : spinEntire N) (x d : WeylPair) :
    probeEntire (fun z => F.axialState (L z x,N z d)) := by
  have j (i : Fin 2) : probeEntire (fun z => F.rightHook.j i (N z d)) :=
    (probe_coordinates (f := fun z => N z d) (b d)).linear (spinColumn (F.J i))
  simp only [PointMultiplet.axial_slots_read,spinEval]
  exact ((j 0).smul (a x 0)).add ((j 1).smul (a x 1))

include h in
theorem fieldArc.axial (i : Fin 2) (d : WeylPair) :
    A (F.rightHook.j i d) = F.rightHook.j i (M d) := by
  obtain ⟨L,N,g,U,a,b,e,f,x,y,p,r,rfl⟩ := h
  have q := (p (F.axialState (spinUnit i,d))).unique
    (axial_entire (F:=F) a b (spinUnit i) d)
    (fun t => by simp only [r,e,f,R.axial])
  have k (w : WeylPair) : F.axialState (spinUnit i,w) = F.rightHook.j i w :=
    (F.axial_slots LinearMap.id i w).1.symm
  simpa only [x,y,Module.End.one_apply,k] using congrFun q Complex.I

include h in
theorem fieldArc.quartic (Y : SpecialTensor R) (d : WeylPair) :
    A (Y.table (dottedMonomial 4 d)) = Y.table (dottedMonomial 4 (M d)) := by
  obtain ⟨L,N,g,U,a,b,e,f,x,y,p,r,rfl⟩ := h
  have k : probeEntire (fun z => Y.table (dottedMonomial 4 (N z d))) := by
    simpa only [spinPair_dotted] using (pure_entire a b 0 4 0 d).linear Y.table
  have q := (p (Y.table (dottedMonomial 4 d))).unique k
    (fun t => by simp only [r,f,Y.rotate])
  simpa only [y] using congrFun q Complex.I

theorem dottedOnly.cancel {A' : Module.End ℂ V} {N : Module.End ℂ WeylPair}
    (a : dottedOnly K M A) (b : dottedOnly K N A') (e : M*N = 1) :
    ∀ v, A (A' v) = v := by
  have q := a.compose b
  rw [e] at q
  have u : dottedOnly K 1 1 := fun _ _ _ => rfl
  exact fun v => LinearMap.congr_fun (q.unique u) v

include D in
theorem dotted_equiv {N : Module.End ℂ WeylPair} (m : unitSpin M) (n : unitSpin N)
    (mn : M*N=1) (nm : N*M=1) :
    ∃ e : V ≃ₗ[ℂ] V, fieldArc R M e.toLinearMap := by
  obtain ⟨A,a⟩ := field_arc_exists D m
  obtain ⟨A',b⟩ := field_arc_exists D n
  have x := fieldArc.powers D a
  have y := fieldArc.powers D b
  exact ⟨{ toLinearMap := A, invFun := A', left_inv := y.cancel x nm,
           right_inv := x.cancel y mn },a⟩

#print axioms XuGap.NativeSchwartz.axial_entire
#print axioms XuGap.NativeSchwartz.fieldArc.axial
#print axioms XuGap.NativeSchwartz.fieldArc.quartic
#print axioms XuGap.NativeSchwartz.dottedOnly.cancel
#print axioms XuGap.NativeSchwartz.dotted_equiv
end XuGap.NativeSchwartz
