import XuGap.PhysicalQuartic

/-!
# All four low powers on the very fields used in the physical motion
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
    {s one : V} {v : ℂ} {u : WeylPair}

/-- Kinematic change from the laboratory spinor to a fixed reference spinor. -/
def SpinKinematics.frames (B : SpinKinematics Z.action) : Prop :=
  ∀ u, spinRay u 0 = 1 → ∃ (y : WeylPair) (T : SpinFrame Z u y),
    ∀ E : GapScale, B.matrix (T.boost E).g u = (boostFactor E (1/2))⁻¹ • y

variable (d : B.frames)

include A d in
theorem SpinMultiplet.quartic_law : EvenSpinLaw C 2 R := by
  refine ⟨A.tensor_even,fun z => ?_⟩
  have h : spinLine z ≠ 0 := fun e => by
    have k := congrFun e 0
    simp [spinLine] at k
  obtain ⟨c,hc,hc'⟩ := unit_spinor h
  obtain ⟨y,T,b⟩ := d _ hc'
  have ht := T.quartic A.tensor b
  let r := (c:ℂ)^4
  have hr : r ≠ 0 := pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hc.ne')
  refine ⟨_,y,T,r⁻¹ • R (dottedQuartic y),?_,(A.tensor_even _).scale _,?_⟩
  · rw [spinRay_scale,spinRay_line] at hc' ⊢
    rw [PiLp.smul_apply,smul_eq_mul] at hc'
    rw [eq_inv_of_mul_eq_one_left hc']
    rfl
  rw [dottedQuartic_scale,Complex.conj_ofReal,dottedQuartic_line,map_smul] at ht
  simpa only [r,inv_smul_smul₀ hr] using ht.scale r⁻¹

variable (P : CapLift Z.action) (h : PointScalar F s) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) (hs : C.HasParity false s)
    (hv : C.point s Z.fields.vacuum Z.fields.vacuum = v)

include A d P h k hn hs hv in
theorem SpinMultiplet.low_line (w : Momentum) (u : WeylPair) :
    LowLine C (s-v • one) (F.rayCurrent u) (F.oneForm w (conj u))
      (F.movingPrimitive w u (spinPartner (conj u)) (R (dottedQuartic u))) :=
  h.low_line k hn hs hv A.current_even (MultipletChart.axial_frames A.vector d) P
    (A.quartic_law d) _ _ _ _

include A d P h k hn hs hv in
theorem SpinMultiplet.moving_low (x : Spatial) (hu : spinRay u 0 = 1) :
    let b := F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u))
    MovingSite F x u (spinPartner (conj u)) s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b ∧
    LowLine C (s-v • one) (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b :=
  ⟨(h.paired x hu (A.curl hu)).2,A.low_line d P h k hn hs hv _ _⟩

#print axioms XuGap.SpinMultiplet.quartic_law
#print axioms XuGap.SpinMultiplet.low_line
#print axioms XuGap.SpinMultiplet.moving_low

end XuGap
