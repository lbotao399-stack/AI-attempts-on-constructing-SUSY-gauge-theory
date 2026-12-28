import XuGap.MeanTensor

/-!
# The scalar relation and angular mean give the collision in every transverse direction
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

/-- The unit, scalar coefficient, tensor expansion and primitive are chosen
before the ray. The relation is tested only on separated probes. -/
structure CommonCollision (A : SpinMultiplet C B R) (K : UnitGradient D S P (H →L[ℂ] H))
    (L : FinitePart) (one : V) (v : ℂ) where
  Φ : AngularWord P Unit
  U : MeanExpansion A P
  decomposition : DottedDecomposition A S K.v
  scalar : ∀ j, L.value (Φ.test () j) - v^2 * P.eval j one = P.eval j (S.q K.v)
  target : S.target (S.q K.v) = S.q K.v

variable {A} (a : CommonCollision A K L one v)

omit [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E₁] in
theorem CommonCollision.relation :
    a.Φ.part L () - v^2 • one = S.q K.v := by
  apply P.detects
  intro j
  rw [map_sub,map_smul,smul_eq_mul,← a.Φ.test_part]
  exact a.scalar j

structure MeanDescent (a : CommonCollision A K L one v) (hu : spinRay u 0 = 1) where
  Q : I → I
  T : Fin 2 → I → I
  moveQ : ∀ j x, P.eval j ((A.rotationFields hu).q x) = P.eval (Q j) x
  moveP : ∀ i j x, P.eval j ((A.rotationFields hu).p i x) = P.eval (T i j) x
  first : ∀ i j, a.U.test (conj u) i (Q j) =ᶠ[atTop] a.Φ.test () (T i j)

variable (p : A.tensorFields) (k : ScalarIdentity F one)
    {T : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
    {Y : RotationShell (A.rotationFields hu) T φ I'} (c : A.cartan Y)
    (r : MeanDescent a hu)

def CommonCollision.descent (a : CommonCollision A K L one v) (hu : spinRay u 0 = 1)
    (p : A.tensorFields) (k : ScalarIdentity F one)
    {Y : RotationShell (A.rotationFields hu) T φ I'} (c : A.cartan Y) (r : MeanDescent a hu) :
    CollisionDescent K L (a.decomposition.frame A hu) u
      (A.pointBoost hu (A.rotation_slot hu) p) Y where
  Φ := a.Φ
  U := a.U.word (conj u)
  one := one
  ξ := v^2
  scalar := a.relation
  target := by rw [a.relation,a.target]
  invariant := a.decomposition.invariant A hu a.relation
  Q := r.Q
  L := r.T
  move_q := r.moveQ
  move_p := r.moveP
  descent := r.first
  constant i := by
    change F.rightHook.p i (conj u) one = 0
    simp only [HookFrame.p,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
      k.stationary,smul_zero,add_zero]
  t := leftEigen
  nonzero := leftEigen_nonzero
  spin_U i := by rw [a.U.read]; exact c.first A Y (a.U.covariant L) i _
  spin_Y i := c.gradient A Y (a.decomposition.orbit A hu) i _
  weight_U := a.U.boost hu L
  odd_U := a.U.odd L _ _
  weight_Y := a.decomposition.frame_weight A hu p
  odd_Y := a.decomposition.frame_odd A hu p
  derivative := A.translation_shift hu (A.rotation_slot hu)
  even_p := A.even_translation (A.rotation_slot hu)

omit [FiniteDimensional ℂ E₀] [FiniteDimensional ℂ E₁] in
include k c r in
theorem CommonCollision.primitive :
    ∃ X, meanComponent L (a.U.word (conj u)) u =
      (A.rotationFields hu).along u (S.fundamental K.v (conj u)) +
        (A.rotationFields hu).q X +
        (A.rotationFields hu).along u ((a.decomposition.frame A hu).higher K.v) ∧
      (A.pointBoost hu (A.rotation_slot hu) p).Weight 2 X ∧ A.act B.central X = X :=
  (a.descent hu p k c r).select

#print axioms XuGap.CommonCollision.relation
#print axioms XuGap.CommonCollision.primitive

end XuGap
