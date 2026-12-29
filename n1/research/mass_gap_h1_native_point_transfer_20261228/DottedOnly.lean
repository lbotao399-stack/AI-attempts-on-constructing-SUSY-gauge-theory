import D4Bridge.FieldPass

/-! The dotted action at the continued endpoint is determined by its values on the original tensor powers. -/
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

def dottedOnly (K : TensorBasis V) (M : Module.End ℂ WeylPair) (A : Module.End ℂ V) : Prop :=
  ∀ k u d, A (K.inject k (spinPairPower _ _ u d)) =
    K.inject k (spinPairPower _ _ u (M d))

def fieldArc (R : PointLorentz C B) (M : Module.End ℂ WeylPair) (A : Module.End ℂ V) : Prop :=
  ∃ (L N : ℂ → Module.End ℂ WeylPair) (g : ℝ → Λ) (U : ℂ → Module.End ℂ V),
    spinEntire L ∧ spinEntire N ∧ (∀ t : ℝ, L t = B.matrix (g t)) ∧
    (∀ t : ℝ, N t = dottedMap (B.matrix (g t))) ∧
    L Complex.I = 1 ∧ N Complex.I = M ∧
    (∀ v, probeEntire (fun z => U z v)) ∧ (∀ t : ℝ, U t = R.act (g t)) ∧ U Complex.I = A

theorem dotted_det {M : Module.End ℂ WeylPair} (h : unitSpin M) : unitSpin (dottedMap M) := by
  unfold unitSpin at h ⊢
  simpa only [dottedMap_unit,Pi.star_apply,map_sub,map_mul,map_one] using congrArg conj h

include D in
theorem field_arc_exists {M : Module.End ℂ WeylPair} (h : unitSpin M) :
    ∃ A, fieldArc R M A := by
  obtain ⟨L,N,g,a,b,e,f,x,y⟩ := all_pass B (dotted_det h)
  obtain ⟨U,p,r⟩ := tensor_paths D a b e f
  have k : dottedMap (dottedMap M) = M := by ext v i; simp [dottedMap]
  exact ⟨_,L,N,g,U,a,b,e,f,x,y.trans k,p,r,rfl⟩

variable {A : Module.End ℂ V} {M : Module.End ℂ WeylPair}

include D in
theorem fieldArc.powers (h : fieldArc R M A) : dottedOnly K M A := by
  obtain ⟨L,N,g,U,a,b,e,f,x,y,p,r,rfl⟩ := h
  intro k u d
  have w := (pure_entire a b _ _ u d).linear (K.inject k)
  have q := (p (K.inject k (spinPairPower _ _ u d))).unique w
    (fun t => by simp only [r,e,f,D.turn])
  simpa only [x,y,Module.End.one_apply] using congrFun q Complex.I

theorem dottedOnly.unique {A' : Module.End ℂ V} (a : dottedOnly K M A)
    (b : dottedOnly K M A') : A = A' := by
  apply K.ext
  intro k v
  have w : A.comp (K.inject k) = A'.comp (K.inject k) := by
    apply spinPair_ext
    intro u d
    simp only [LinearMap.comp_apply,a k,b k]
  exact LinearMap.congr_fun w v

theorem dottedOnly.compose {A' : Module.End ℂ V} {N : Module.End ℂ WeylPair}
    (a : dottedOnly K M A) (b : dottedOnly K N A') :
    dottedOnly K (M*N) (A*A') := by
  intro k u d
  rw [Module.End.mul_apply,b k,a k,Module.End.mul_apply]

#print axioms XuGap.NativeSchwartz.dottedOnly
#print axioms XuGap.NativeSchwartz.fieldArc
#print axioms XuGap.NativeSchwartz.dotted_det
#print axioms XuGap.NativeSchwartz.field_arc_exists
#print axioms XuGap.NativeSchwartz.fieldArc.powers
#print axioms XuGap.NativeSchwartz.dottedOnly.unique
#print axioms XuGap.NativeSchwartz.dottedOnly.compose
end XuGap.NativeSchwartz
