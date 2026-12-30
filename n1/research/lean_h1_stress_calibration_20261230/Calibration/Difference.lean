import Calibration.Limits

/-! Uniqueness for differences of two source readings on a dense set of centers. Equality of limiting columns recovers exact equality at every cleared radius. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {K : TensorBasis V} {z : ℕ → Momentum}

include P in
theorem same_readings (hz : DenseRange z) (κ μ : ℝ) (a : ι) (j : HookIdx)
    (u v : J.resolution.smooth)
    (h : ∀ i, Tendsto (fun n : ℕ =>
        errorRead C (fzStress F κ) a (localSample (z i) n) j n u v -
        errorRead C (fzStress F μ) a (localSample (z i) n) j n u v) atTop (𝓝 0))
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) {s t : ℝ} (hk : tsupport g ⊆ localCone s)
    (hs : s < t) (ht : 1 ≤ t) :
    errorRead C (fzStress F κ) a g j t u v = errorRead C (fzStress F μ) a g j t u v := by
  obtain ⟨f,hf,rf⟩ := read_density C (fzStress F κ) a j ht u v
  obtain ⟨w,hw,rw'⟩ := read_density C (fzStress F μ) a j ht u v
  have center (i : ℕ) (hi : coneSize (z i) < t) : (f - w) (z i) = 0 := by
    have h1 := density_limit P κ a j u v ht hf rf hi
    have h2 := density_limit P μ a j u v ht hw rw' hi
    have e := tendsto_nhds_unique (h1.sub h2) (h i)
    rw [← mul_sub] at e
    exact (mul_eq_zero.mp e).resolve_left Complex.I_ne_zero
  have same : (fun x => g x * f x) = fun x => g x * w x := by
    funext x
    by_cases h' : g x = 0
    · rw [h',zero_mul,zero_mul]
    have hm : coneSize x ≤ s := hk (subset_tsupport g h')
    have eq : f x - w x = 0 := dense_cone_test hz (hf.sub hw) center x (hm.trans_lt hs)
    rw [sub_eq_zero.mp eq]
  rw [rf g hg,rw' g hg,same]

include P in
theorem same_columns (hz : DenseRange z) (κ μ : ℝ) (a : ι) (j : HookIdx)
    (h : ∀ i (m : ℕ) (u : H), Tendsto (fun n : ℕ =>
      ⟪u,J.cut m (sample C (fzStress F κ) a j (z i) n)⟫_ℂ -
      ⟪u,J.cut m (sample C (fzStress F μ) a j (z i) n)⟫_ℂ) atTop (𝓝 0))
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) {s t : ℝ} (hk : tsupport g ⊆ localCone s)
    (hs : s < t) (ht : 1 ≤ t) :
    columnError C (fzStress F κ) a g j t = columnError C (fzStress F μ) a g j t := by
  refine tendsto_nhds_unique (J.cut_tendsto _) ((J.cut_tendsto _).congr ?_)
  intro m
  apply ext_inner_left ℂ
  intro u
  symm
  rw [← cut_read,← cut_read]
  apply same_readings P hz κ μ _ _ _ _ _ hg hk hs ht
  intro i
  simpa only [cut_read,VacuumStress.sample] using h i m u

#print axioms XuGap.Calibration.same_readings
#print axioms XuGap.Calibration.same_columns

end XuGap.Calibration
