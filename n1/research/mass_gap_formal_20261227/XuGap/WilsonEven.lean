import XuGap.ReturnWeights

/-!
# Even parity of the ordered curl

The one-form and current each change sign. The exceptional
velocity is in the even curl space in every Cartesian direction.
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
variable (r)
variable (T : CapLift Z.action)

include T in
theorem PointParity.curl (P : PointParity R) (Y : SpecialTensor R) (u : WeylPair)
    (w : Momentum) : P.sign (Y.velocity u w) = Y.velocity u w := by
  have e := (R.vector P.axial).velocityB (Y.spin R.aligned u) u (oppositeColumn u) w
  exact P.project_label (C.curl_power T e).1.1

include src H₀ T in
theorem WilsonAction.even (Y : SpecialTensor R) (u : WeylPair) (j : Fin O.n) (f : E) :
    P.sign (O.curlField Y A s u f j) = O.curlField Y A s u f j := by
  simp only [WilsonTable.curlField,WilsonTable.front,WilsonTable.rear,WilsonTable.term,
    PointMultiplet.covector,map_add,map_sub,map_sum,H₀.grade,P.project_label src.scalar.1,
    P.curl T,P.oneForm,P.current,map_neg,LinearMap.neg_apply,neg_neg]

#print axioms XuGap.PointParity.curl
#print axioms XuGap.WilsonAction.even

end XuGap
