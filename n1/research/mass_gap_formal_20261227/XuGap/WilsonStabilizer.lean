import XuGap.WilsonWeight
import XuGap.WilsonEven

/-!
# The angular stabilizer for the actual tested displacement

The inverse divergence was put into the angular tests before
expansion. Both mode spaces now use the same coordinates.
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
variable (h : R.Weights) {ω : UnitSphere₃}
    (hw : ω.val 0 = 0) (hp : ⟪ω.val,spinRay u⟫_ℝ = 0)

include H₀ hs T hw hp in
theorem WilsonAction.stabilizer :
    AngularStabilizer (d.motion src p₀ hu tr) (r.pointBoost P h) ω where
  parity f j := H₀.even src T Y u j f
  boost t := by
    let Q := K.T (r.returnBoost t)
    refine ⟨Q,Q,LinearMap.adjoint Q,fun _ => rfl,fun _ => rfl,K.fixed r hw hp t,?_⟩
    intro f j
    have e := H₀.weight (t := t) r hs Y j f
    rw [r.return_act] at e
    exact e

#print axioms XuGap.WilsonAction.stabilizer

end XuGap
