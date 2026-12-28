import XuGap.WindowExpansion

/-!
# Directional Wilson values for the radial words

The physical direction is evaluated before the radius factor is
inserted. Subtraction respects the same ordered fields as in the
Euclidean displacement.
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
variable {ω : UnitSphere₃} {p : ℂ × E}

def WilsonTable.integrable (O : WilsonTable E V) :=
  ∀ j t, 0 ≤ t → IntervalIntegrable (O.c j) volume 0 t

def WilsonTable.difference (O : WilsonTable E V) (s v : V) (p : ℂ × E) (j : Fin O.n) :=
  O.op j p v s - O.op j p s v

def WilsonTable.gradientAt (ω : UnitSphere₃) (s v : V) (t : ℝ) :=
  radiusC t • (O.value v s (1,A.eval ω) t - O.value s v (1,A.eval ω) t)

def WilsonTable.curlAt (ω : UnitSphere₃) (s a v w : V) (t : ℝ) :=
  O.gradientAt A ω s w t + radiusC t • O.rayValue A ω a v t

variable {A O}

omit [FiniteDimensional ℂ E] in
theorem WilsonTable.integrable.radial (e : O.integrable) (j : Fin O.n) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (radialSeries O.c j) volume 0 t := by
  apply (e j t ht).continuousOn_mul
  unfold radiusC
  fun_prop

omit [Fintype α] [FiniteDimensional ℂ E] in
theorem WilsonTable.gradient_sum (t : ℝ) :
    O.gradientAt A ω s v t = ∑ j, radialSeries O.c j t • O.difference s v (1,A.eval ω) j := by
  simp only [gradientAt,value,radialSeries,difference,Finset.smul_sum,smul_sub,smul_smul,
    Finset.sum_sub_distrib]

omit [Fintype α] [FiniteDimensional ℂ E] in
theorem WilsonTable.curl_sum (t : ℝ) :
    O.curlAt A ω s a v w t = ∑ j, radialSeries O.c j t •
      (O.difference s w (1,A.eval ω) j + O.both a v (1,A.eval ω) j) := by
  rw [curlAt,gradient_sum,ray_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  simp only [smul_smul,radialSeries,smul_add]

#print axioms XuGap.WilsonTable.integrable.radial
#print axioms XuGap.WilsonTable.gradient_sum
#print axioms XuGap.WilsonTable.curl_sum

end XuGap
