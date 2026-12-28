import XuGap.WilsonAction

/-!
# The polarized scalar coefficient on the constant mode

Evaluation at the scalar doubles the original product. A
space-time rotation acts on both entries, whereas the Cartan
operator is a derivation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable (O : WilsonTable E V)
variable {A O Y} (d : OrderedOPE Y A O P₀ L s)
variable (tr : AngularTranslation ρ G F L)
variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {K : OrbitalLift A B} {D : LeftCasimir P W} {r : RestAxes B u}
    {j : Fin O.n} {g : Λ} {b₀ c₀ : ℂ} {ξ : Momentum → V}
variable (H₀ : WilsonAction P W K O) (hs : ∀ g, R.act g s = s)
    (hl : ∀ g, R.act g l = l)

def WilsonTable.slot (O : WilsonTable E V) (s : V) (t : ℝ) : Module.End ℂ V :=
  ∑ j, O.c j t • ((O.op j (1,0)).flip s + O.op j (1,0) s)

omit [FiniteDimensional ℂ E] in
theorem WilsonTable.slot_apply (O : WilsonTable E V) (s v : V) (t : ℝ) :
    O.slot s t v = ∑ j, O.c j t • O.both s v (1,0) j := by
  simp only [slot,both,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.flip_apply]

include H₀ src in
omit [FiniteDimensional ℂ E] in
theorem WilsonAction.sign (v : V) : P.sign (O.slot s t v) = O.slot s t (P.sign v) := by
  simp only [WilsonTable.slot_apply,WilsonTable.both,map_sum,map_smul,map_add,
    H₀.grade,P.project_label src.scalar.1]

include H₀ hs in
omit [FiniteDimensional ℂ E] in
theorem WilsonAction.group (g : Λ) (v : V) :
    R.act g (O.slot s t v) = O.slot s t (R.act g v) := by
  simp only [WilsonTable.slot_apply,WilsonTable.both,map_sum,map_smul,map_add,
    H₀.constant,hs]

include H₀ hs in
omit [FiniteDimensional ℂ E] in
theorem WilsonAction.generator (D : LeftCasimir P W) (v : V) :
    W.act (O.slot s t v) = O.slot s t (W.act v) := by
  have e := D.trivial s (D.scalar s hs)
  simp only [WilsonTable.slot_apply,WilsonTable.both,map_sum,map_smul,map_add,
    H₀.cartan,e,map_zero,LinearMap.zero_apply,add_zero,zero_add]

#print axioms XuGap.WilsonTable.slot_apply
#print axioms XuGap.WilsonAction.sign
#print axioms XuGap.WilsonAction.group
#print axioms XuGap.WilsonAction.generator

end XuGap
