import XuGap.OrbitalFixed

/-!
# Tensor covariance before taking a limit

The inputs are identities on the finite coefficient tensors.
The left Cartan generator acts by the ordinary Leibniz rule on
the constant mode. The angular contribution enters the group action.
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

structure WilsonAction (P : PointParity R) (W : PointRotation (F.rightHook.q (spinUnit 1)))
    (K : OrbitalLift A B) (O : WilsonTable E V) : Prop where
  grade : ∀ j p v w, P.sign (O.op j p v w) = O.op j p (P.sign v) (P.sign w)
  rotate : ∀ g j p v w, R.act g (O.op j p v w) =
    O.op j (modeLift (K.T g) p) (R.act g v) (R.act g w)
  cartan : ∀ j v w, W.act (O.op j (1,0) v w) =
    O.op j (1,0) (W.act v) w + O.op j (1,0) v (W.act w)

variable (H₀ : WilsonAction P W K O)

include H₀ in
omit [FiniteDimensional ℂ E] in
theorem WilsonAction.constant (g : Λ) (j : Fin O.n) (v w : V) :
    R.act g (O.op j (1,0) v w) = O.op j (1,0) (R.act g v) (R.act g w) := by
  rw [H₀.rotate,modeLift_apply]
  simp only [map_zero]

#print axioms XuGap.WilsonAction.constant

end XuGap
