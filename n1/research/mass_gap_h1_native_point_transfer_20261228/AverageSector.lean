import D4Bridge.RotatedSample

/-! Compare the sector to the mean of the rotated coefficients. Individual rotations need not give the same sector reading. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V} {c : FinitePart} {ξ : ℂ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} {Y : SpecialTensor R} {d : ℕ}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
attribute [local instance] mean_finite
variable {O : WilsonTable (AngularHilbert d) V}


variable {G E X : Type} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup X] [Module ℂ X]
    {a : G → ℂ} {u : G → ℝ → E} {z : E} {β : ℝ → ℂ}


def sectorMeanTest (P₀ : Separated I V) (A₀ : SiteData I V)
    (O : WilsonTable (AngularHilbert d) V) (s l : V)
    (L : E →ₗ[ℂ] V) (β : ℝ → ℂ) (v : ℝ → E) : Prop :=
  ∀ i ∈ comparisonPanel P₀ O s l L,
    Tendsto (fun t => siteAverage A₀ s i t - β t * P₀.eval i l -
      P₀.eval i (L (v t))) atTop (𝓝 0)

theorem sector_mean_test (w : ∑ g, a g = 1) (L : E →ₗ[ℂ] V)
    (test : sectorExpansion P₀ A₀ O s l L β u) :
    sectorMeanTest P₀ A₀ O s l L β (rotationMean a u) := by
  intro i hi
  have e := tendsto_finset_sum Finset.univ fun g _ => (test i hi g).const_smul (a g)
  simpa only [rotationMean,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,w,one_mul,mul_zero,Finset.sum_const_zero] using e

theorem average_sector (err : observedMoments Y s P₀ A₀ O)
    (L : E →ₗ[ℂ] V) {v : ℝ → E} (hu : c.HasValue v z)
    (test : sectorMeanTest P₀ A₀ O s l L β v) :
    O.collision c s - c.value β • l = L z := by
  have one : ∑ _ : Unit, (1 : ℂ) = 1 := by simp
  have e : c.HasValue (rotationMean (fun _ : Unit => 1) (fun _ => v)) z := by
    have h : rotationMean (fun _ : Unit => 1) (fun _ => v) = v := by
      funext t
      simp [rotationMean]
    rw [h]
    exact hu
  exact mean_identified err one L e (fun i hi _ => test i hi)

#print axioms XuGap.NativeSchwartz.sectorMeanTest
#print axioms XuGap.NativeSchwartz.sector_mean_test
#print axioms XuGap.NativeSchwartz.average_sector
end XuGap.NativeSchwartz
