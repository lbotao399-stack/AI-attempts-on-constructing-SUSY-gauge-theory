import XuGap.PointParity
import XuGap.ChartAssembly

/-!
# Operator distributions on a common space of compact real tests

A single linear retraction serves every field. All distributional
identities below are evaluated on its fixed subspace.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}


def testRetraction {E : Type} [AddCommGroup E] [Module ℝ E] (A : Submodule ℝ E) :
    E →ₗ[ℝ] A := (LinearMap.id : A →ₗ[ℝ] A).exists_extend.choose

theorem testRetraction_fixed {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Submodule ℝ E} {u : E} (hu : u ∈ A) :
    testRetraction A u = ⟨u,hu⟩ :=
  DFunLike.congr_fun (LinearMap.id : A →ₗ[ℝ] A).exists_extend.choose_spec (⟨u,hu⟩ : A)

def compactPart : HookFn →ₗ[ℝ] compactHooks := testRetraction compactHooks

theorem compactPart_fixed (hf : HasCompactSupport f.val) :
    compactPart f = ⟨f,hf⟩ := testRetraction_fixed (A := compactHooks) hf

theorem compact_hookD (j : HookIdx) (hf : HasCompactSupport f.val) :
    HasCompactSupport (hookD j f).val :=
  (hf.fderiv ℝ).comp_left (g := fun L : Momentum →L[ℝ] ℝ => L (hookUnit j)) (by simp)

theorem MultipletChart.read_real (p : Bool) (v : V) (g : compactHooks) :
    Z.fields.compactOperator (C.label p v) g =
      C.readTest p (realSpaceTest g.val g.property) v :=
  (C.sample _ (realSpaceTest_compact g.val g.property) p v).symm

def MultipletChart.gradeDensity (p : Bool) :
    V →ₗ[ℂ] Density J.resolution.smooth where
  toFun w := (Z.fields.compactOperator (C.label p w)).comp compactPart
  map_add' u w := by
    apply LinearMap.ext
    intro g
    simp only [LinearMap.comp_apply,LinearMap.add_apply,C.read_real,map_add]
  map_smul' a w := by
    apply LinearMap.ext
    intro g
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,C.read_real,map_smul,RingHom.id_apply]

def MultipletChart.onHooks : V →ₗ[ℂ] Density J.resolution.smooth :=
  C.gradeDensity false + C.gradeDensity true

theorem MultipletChart.onHooks_sample (v : V) (hf : HasCompactSupport f.val) :
    C.onHooks v f =
      (Z.fields.smear (C.label false v) (realSpaceTest f hf)).act +
      (Z.fields.smear (C.label true v) (realSpaceTest f hf)).act := by
  change Z.fields.compactOperator _ (compactPart f) + Z.fields.compactOperator _
    (compactPart f) = _
  rw [compactPart_fixed hf]
  rfl

theorem MultipletChart.match_onHooks {i : ι} (h : C.represents i v)
    (hf : HasCompactSupport f.val) :
    Z.fields.hookOperator i f = C.onHooks v f := by
  rw [Z.fields.hook_compact i f hf,C.onHooks_sample v hf,
    ← C.sample _ (realSpaceTest_compact f hf),← C.sample _ (realSpaceTest_compact f hf)]
  exact (h _ (realSpaceTest_compact f hf)).symm

#print axioms XuGap.testRetraction_fixed
#print axioms XuGap.compactPart_fixed
#print axioms XuGap.compact_hookD
#print axioms XuGap.MultipletChart.read_real
#print axioms XuGap.MultipletChart.onHooks_sample
#print axioms XuGap.MultipletChart.match_onHooks

end XuGap
