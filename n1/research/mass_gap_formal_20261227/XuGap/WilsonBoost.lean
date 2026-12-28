import XuGap.OrbitalContraction

/-!
# The two orderings have the same boost factor

Only the designated displaced entry carries a Cartesian index.
There is no exchange of point fields.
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
variable (r) (hx : AxisExpansion ξ)
    (hξ : ∀ y, R.act (r.returnBoost t) (ξ y) =
      b₀ • ξ (Z.action.position (r.returnBoost t) y))
    (hv : R.act (r.returnBoost t) v = c₀ • v)

include H₀ hx hξ hv in
theorem WilsonAction.front (j : Fin O.n) (f : E) :
    R.act (r.returnBoost t) (O.front A ξ v f j) =
      (b₀*c₀) • O.front A ξ v (K.T (r.returnBoost t) f) j := by
  let J₀ := (O.op j).compr₂ (LinearMap.applyₗ (R := ℂ) v)
  refine K.factor r hx f t J₀ (fun k => O.op j (A.shift f k) (ξ (euclidAxis k)) v)
    (b₀*c₀) ?_
  intro k
  rw [H₀.rotate,hξ,hv,map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm c₀]
  rfl

include H₀ hx hξ hv in
theorem WilsonAction.rear (j : Fin O.n) (f : E) :
    R.act (r.returnBoost t) (O.rear A ξ v f j) =
      (b₀*c₀) • O.rear A ξ v (K.T (r.returnBoost t) f) j := by
  refine K.factor r hx f t ((O.op j).flip v) (fun k => O.op j (A.shift f k) v (ξ (euclidAxis k)))
    (b₀*c₀) ?_
  intro k
  rw [H₀.rotate,hξ,hv,map_smul,map_smul,LinearMap.smul_apply,smul_smul]
  rfl

#print axioms XuGap.WilsonAction.front
#print axioms XuGap.WilsonAction.rear

end XuGap
