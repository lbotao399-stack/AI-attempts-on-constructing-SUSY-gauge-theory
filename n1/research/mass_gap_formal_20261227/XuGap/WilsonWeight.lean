import XuGap.ReturnWeights
import XuGap.WilsonBoost

/-!
# Weight two of the full ordered angular primitive

The current and one-form give three halves plus one half.
The curl and scalar give two plus zero.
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

theorem return_factors (t : ℝ) :
    (Real.exp (t*(1/2)):ℂ) * Real.exp (t*(3/2)) = (Real.exp (t*2):ℂ) := by
  rw [← Complex.ofReal_mul,← Real.exp_add,show t*(1/2)+t*(3/2) = t*2 by ring]

include H₀ hs in
theorem WilsonAction.weight (Y : SpecialTensor R) (j : Fin O.n) (f : E) :
    R.act (r.returnBoost t) (O.curlField Y A s u f j) =
      (Real.exp (t*2):ℂ) • O.curlField Y A s u (K.T (r.returnBoost t) f) j := by
  have e : R.act (r.returnBoost t) s = (1:ℂ) • s := by rw [hs,one_smul]
  have a := H₀.front r (Y.velocity_axis u) (r.return_curl Y t) e j f
  have b := H₀.rear r (Y.velocity_axis u) (r.return_curl Y t) e j f
  have c := H₀.front r (F.covector_axis _) (r.return_covector R t) (r.return_current R t) j f
  have d := H₀.rear r (F.covector_axis _) (r.return_covector R t) (r.return_current R t) j f
  simp only [WilsonTable.curlField,map_add,map_sub,a,b,c,d,mul_one,
    return_factors,smul_add,smul_sub]

#print axioms XuGap.return_factors
#print axioms XuGap.WilsonAction.weight

end XuGap
