import XuGap.CartesianSlot

/-!
# The three moving weights in the transverse little group

The transformed velocity is evaluated on the transformed position.
No comparison of fields at distinct positions is needed here.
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

theorem reverse_weight (j t : ℝ) (a b : V)
    (h : a = boostFactor (Real.exp t) j • b) :
    b = (Real.exp (t*j):ℂ) • a := by
  rw [h,boostFactor_exp,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

variable (R)

theorem RestAxes.return_current (t : ℝ) :
    R.act (r.returnBoost t) (F.rayCurrent u) = (Real.exp (t*(3/2)):ℂ) • F.rayCurrent u :=
  reverse_weight _ _ _ _ (R.ray (r.return_left t))

theorem RestAxes.return_covector (t : ℝ) (y : Momentum) :
    R.act (r.returnBoost t) (F.covector (conj u) y) =
      (Real.exp (t*(1/2)):ℂ) • F.covector (conj u) (Z.action.position (r.returnBoost t) y) :=
  reverse_weight _ _ _ _ (R.velocity (r.return_left t) _)

variable {R}

theorem RestAxes.return_curl (Y : SpecialTensor R) (t : ℝ) (y : Momentum) :
    R.act (r.returnBoost t) (Y.velocity u y) =
      (Real.exp (t*2):ℂ) • Y.velocity u (Z.action.position (r.returnBoost t) y) :=
  reverse_weight _ _ _ _ (R.moving (r.return_left t) (r.return_right t)
    (Y.moving (r.return_left t)) y)

#print axioms XuGap.reverse_weight
#print axioms XuGap.RestAxes.return_current
#print axioms XuGap.RestAxes.return_covector
#print axioms XuGap.RestAxes.return_curl

end XuGap
