import XuGap.PairVariation

/-!
# The actual angular words and the common linear gradient test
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

def AngleModes.current (L : I → ℝ → SpherePair V) (s a : V) (f : E)
    (k : I) (t : ℝ) := pairSum (ρ.pair (A.val f) (L k t)) s a

def AngleModes.gradient (L : I → ℝ → SpherePair V) (F : PointMultiplet Z.fields.susy V τ)
    (s : V) (f : E) (k : I) (t : ℝ) : WeylPair →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, ((A.entry f i j L k t).flip s -
    A.entry f i j L k t s).comp (F.oneForm (euclidAxis j))

def AngleModes.angularN (L : I → ℝ → SpherePair V) (F : PointMultiplet Z.fields.susy V τ)
    (s : V) (b : E × WeylPair) (k : I) (t : ℝ) :=
  ∑ i, ∑ j, pairDiff (A.entry b.1 i j L k t) s (F.oneForm (euclidAxis j) b.2)

def AngleModes.angularM (L : I → ℝ → SpherePair V) (Y : SpecialTensor R) (s : V)
    (u : WeylPair) (f : E) (k : I) (t : ℝ) :=
  ∑ i, ∑ j, pairCurl (A.entry f i j L k t) s (F.rayCurrent u)
    (F.oneForm (euclidAxis j) (conj u)) (Y.velocity u (euclidAxis j))

omit [MeasurableSpace Λ] in
theorem AngleModes.column_read (f : E) (k : I) :
    A.angularN L F s (f,z) k t = A.gradient L F s f k t z := by
  simp only [angularN,gradient,pairDiff,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.flip_apply]

variable (tr : AngularTranslation ρ G F L)

include tr in
omit [MeasurableSpace Λ] in
theorem AngularTranslation.currents (k : I) :
    ∀ᶠ t in atTop, ∀ f s a, A.current L s a f k t =
      ∑ i, ∑ j, (pairDrift (A.entry f i j L k t) (F.vectorEnd (euclidAxis j)) a s +
        pairDrift (A.entry f i j L k t) (F.vectorEnd (euclidAxis j)) s a) := by
  filter_upwards [tr.moment A k] with t ht
  intro f s a
  simp only [AngleModes.current,pairSum,ht,Finset.sum_add_distrib]

#print axioms XuGap.AngleModes.column_read
#print axioms XuGap.AngularTranslation.currents

end XuGap
