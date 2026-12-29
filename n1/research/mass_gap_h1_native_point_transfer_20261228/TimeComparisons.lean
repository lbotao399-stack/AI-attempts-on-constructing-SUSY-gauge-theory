import D4Bridge.FiniteComparisons

/-! Arbitrarily far inside a radial tail, at most n times detect all linear identities among n independent radial germs. These times depend only on the radial functions. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

def radialReading {n : ℕ} (f : Fin n → ℝ → ℂ) (start : ℝ) (t : Set.Ici start) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ := ∑ j, f j t • LinearMap.proj j

theorem radial_apply {n : ℕ} (f : Fin n → ℝ → ℂ) (start : ℝ) (t : Set.Ici start)
    (x : Fin n → ℂ) :
    radialReading f start t x = ∑ j, f j t * x j := by
  simp only [radialReading,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul]

def timeSamples {n : ℕ} (f : Fin n → ℝ → ℂ) (start : ℝ) :=
  sensors ⊤ (radialReading f start)

theorem time_count {n : ℕ} (f : Fin n → ℝ → ℂ) (start : ℝ) :
    (timeSamples f start).card ≤ n := by
  have le := (finite_sensors ⊤ (radialReading f start)).choose_spec.1
  simpa [timeSamples,sensors] using le

theorem time_detect {n : ℕ} {f : Fin n → ℝ → ℂ} (hf : RadialBasis f)
    (start : ℝ) (x : Fin n → ℂ)
    (h : ∀ t ∈ timeSamples f start, ∑ j, f j t * x j = 0) : ∀ j, x j = 0 := by
  have he := sensors_detect (L := radialReading f start)
    (show x ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) from Submodule.mem_top)
    (fun t ht => (radial_apply f start t x).trans (h t ht))
  apply hf
  filter_upwards [eventually_ge_atTop start] with t ht
  exact (radial_apply f start ⟨t,ht⟩ x).symm.trans (he ⟨t,ht⟩)

theorem time_comparison (start : ℝ) (p : TurnProbe P B₀ m I)
    (h : ∀ t ∈ timeSamples T.c start, rowComparison P A P₀ p (totalRow T t) = 0) :
    ∀ j, rowComparison P A P₀ p (T.coeff j) = 0 := by
  apply time_detect T.independent start
  intro t ht
  simpa only [totalRow,map_sum,map_smul,smul_eq_mul] using h t ht

#print axioms XuGap.NativeSchwartz.radialReading
#print axioms XuGap.NativeSchwartz.radial_apply
#print axioms XuGap.NativeSchwartz.timeSamples
#print axioms XuGap.NativeSchwartz.time_count
#print axioms XuGap.NativeSchwartz.time_detect
#print axioms XuGap.NativeSchwartz.time_comparison
end XuGap.NativeSchwartz
