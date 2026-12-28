import XuGap.DottedOrbit

/-!
# The translated primitive and the first descendant have the same two left weights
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

variable {E W I : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    {r : RotationFields V} {T : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
    (Y : RotationShell r T φ I) (h : A.cartan Y)

theorem SpinMultiplet.dottedOrbit.derivative {v : V} (a : A.dottedOrbit v)
    (i : Fin 2) (y : WeylPair) (L : V →ₗ[ℂ] ℂ) :
    LeftWeight (fun z => L (A.act (B.diagonalLift z) (F.rightHook.p i y v))) (leftEigen i) := by
  let V' (z : ℂ) := A.act (B.diagonalLift (conj z)) v
  let f (z : ℂ) := L (F.rightHook.p i (diagonalEntries z y) (V' z))
  refine ⟨f,?_,?_⟩
  · have u := differentiableAt_pi.mp (diagonal_analytic y)
    simp only [f,HookFrame.p,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,
      map_smul,smul_eq_mul]
    exact ((u 0).mul (a (L.comp (F.rightHook.d i 0)))).add
      ((u 1).mul (a (L.comp (F.rightHook.d i 1))))
  intro z
  dsimp only [f,V']
  rw [← HookFrame.direction_unit,A.derivative,B.diagonal_spin,B.diagonal_dotted,map_smul,
    LinearMap.smul_apply,HookFrame.direction_unit,map_smul,smul_eq_mul,starRingEnd_self_apply]

include h in
theorem SpinMultiplet.cartan.gradient {v : V} (a : A.dottedOrbit v)
    (i : Fin 2) (y : WeylPair) :
    Y.rotation (F.rightHook.p i y v) = leftEigen i • F.rightHook.p i y v :=
  h.read A Y i _ (a.derivative A i y)

/-- One undotted slot and two dotted slots of the first descendant. -/
def SpinMultiplet.firstTensor (T : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] V) : Prop :=
  ∀ g x y z, A.act g (T x y z) = T (B.matrix g x)
    (dottedMap (B.matrix g) y) (dottedMap (B.matrix g) z)

theorem tensor_diagonal_test (D : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] V)
    (L : V →ₗ[ℂ] ℂ) (y : WeylPair) :
    DifferentiableAt ℂ (fun z => L (D (diagonalEntries z y) (diagonalEntries z y))) 0 := by
  let f (z : ℂ) := diagonalEntries z y
  have u := differentiableAt_pi.mp (diagonal_analytic y)
  have e (z : ℂ) : L (D (f z) (f z)) =
      f z 0 * L (D (spinUnit 0) (f z)) + f z 1 * L (D (spinUnit 1) (f z)) := by
    rw [← congrArg D (spinUnit_expansion (f z))]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  change DifferentiableAt ℂ (fun z => L (D (f z) (f z))) 0
  simp_rw [e]
  exact ((u 0).mul (finite_observation (L.comp (D (spinUnit 0))) (diagonal_analytic y))).add
    ((u 1).mul (finite_observation (L.comp (D (spinUnit 1))) (diagonal_analytic y)))

include h in
theorem SpinMultiplet.cartan.first {D : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] V}
    (a : A.firstTensor D) (i : Fin 2) (y : WeylPair) :
    Y.rotation (D (spinUnit i) y y) = leftEigen i • D (spinUnit i) y y := by
  apply h.read A Y
  intro L
  refine ⟨_,tensor_diagonal_test (D (spinUnit i)) L y,fun z => ?_⟩
  dsimp only
  rw [a,B.diagonal_spin,B.diagonal_dotted,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,map_smul,smul_eq_mul]

#print axioms XuGap.SpinMultiplet.dottedOrbit.derivative
#print axioms XuGap.SpinMultiplet.cartan.gradient
#print axioms XuGap.tensor_diagonal_test
#print axioms XuGap.SpinMultiplet.cartan.first

end XuGap
