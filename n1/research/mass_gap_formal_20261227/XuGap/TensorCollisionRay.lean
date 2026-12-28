import XuGap.CommonCollision

/-!
# One reference collision supplies the frame, all point terms and the higher dotted estimate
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
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable {Ω E₀ E₁ I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    {D : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V WeylPair}
    {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart}
    {s one : V} {v : ℂ} {w : Momentum} {x : Spatial}
    {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

variable {A}

/-- Data before projecting the mean or choosing a primitive. The radial expansion
and its local matching concern actual separated products in the laboratory. -/
structure TensorCollisionRay (a : CommonCollision A K L one v)
    (hu : spinRay u 0 = 1) (p : A.tensorFields) (x : Spatial) (s : V)
    (E W I' : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W] where
  T : RotationTests E
  φ : E →ₗ[ℂ] V →ₗ[ℂ] W
  shell : RotationShell (A.rotationFields hu) T φ I'
  cartan : A.cartan shell
  descent : MeanDescent a hu
  angular : AngularMotion D K.N (conj u) ((A.rotationFields hu).along u) (A.rotationFields hu).q
  stabilizer : AngularStabilizer angular (A.pointBoost hu (A.rotation_slot hu) p) K.w
  shared : C.sharedRay (a.U.word (conj u)) angular.U (D.ev K.w) x s u
  M : WilsonWord (H →L[ℂ] H)
  m : ℕ
  expansion : WilsonAlong J m M
    (C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u))
      (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u))))

variable {p : A.tensorFields} {a : CommonCollision A K L one v}

def TensorCollisionRay.laboratory (b : TensorCollisionRay a hu p x s E W I')
    (k : ScalarIdentity F one) (hs : A.statistics) (ho : A.oddStatistics) (d : B.chargeLaw) :
    LaboratoryRay C x s
      (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u))) u
      (spinPartner (conj u)) (SpinKinematics.frame d hu) K L E W I' where
  R := A.rotationFields hu
  slot := A.rotation_slot hu
  tests := b.T
  coupling := b.φ
  shell := b.shell
  g := a.decomposition.frame A hu
  β := A.pointBoost hu (A.rotation_slot hu) p
  mean := a.descent hu p k b.cartan b.descent
  angular := b.angular
  stabilizer := b.stabilizer
  shared := b.shared
  axes := A.pointAxes hu (A.rotation_slot hu) p hs d
  M := b.M
  m := b.m
  expansion := b.expansion
  dotted := a.decomposition.high A hu d ho

def CommonCollision.rays (a : CommonCollision A K L one v)
    (p : A.tensorFields) (w : Momentum) (s : V) : Prop :=
  let x := (1/2:ℝ) • spatialPart w
  ∀ u, ∀ hu : spinRay u 0 = 1, ⟪w,spinRay u⟫_ℝ = 0 →
    ∃ (E W I' : Type) (_ : AddCommGroup E) (_ : Module ℂ E)
      (_ : AddCommGroup W) (_ : Module ℂ W),
      Nonempty (TensorCollisionRay a hu p x s E W I')

omit [FiniteDimensional ℂ E₀] in
theorem CommonCollision.laboratory (e : a.rays p w s)
    (k : ScalarIdentity F one) (hs : A.statistics) (ho : A.oddStatistics) (d : B.chargeLaw) :
    SpinKinematics.collision C s R d w K L := by
  intro u hu r
  obtain ⟨E,W,I',_,_,_,_,⟨b⟩⟩ := e u hu r
  exact ⟨E,W,I',inferInstance,inferInstance,inferInstance,inferInstance,⟨b.laboratory hu k hs ho d⟩⟩

#print axioms XuGap.CommonCollision.laboratory

end XuGap
