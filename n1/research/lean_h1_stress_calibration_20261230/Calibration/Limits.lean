import Calibration.Columns

/-! Each scalar matrix element of the moving sample has a limit. The density at the center can be taken from any one fixed enclosing wall. -/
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
theorem density_limit (κ : ℝ) (a : ι) (j : HookIdx) (u v : J.resolution.smooth)
    {t : ℝ} (ht : 1 ≤ t) {f : Momentum → ℂ} (hf : Continuous f)
    (rep : ∀ g : SpaceTest, HasCompactSupport ⇑g →
      errorRead C (fzStress F κ) a g j t u v = Complex.I * (∫ x, g x * f x))
    {x : Momentum} (hx : coneSize x < t) :
    Tendsto (fun n : ℕ => errorRead C (fzStress F κ) a (localSample x n) j n u v)
      atTop (𝓝 (Complex.I * f x)) := by
  obtain ⟨r,h1,h2⟩ := exists_between hx
  refine ((localSample_limit x hf).const_mul Complex.I).congr' ?_
  filter_upwards [localSample_inside h1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hkn hn
  have hc := localSample_compact x n
  rw [← rep _ hc,errorRead_eq,errorRead_eq,local_stability P
    (fun i l b => fz_even F κ b i l) (normalized_conservation κ) ht h2 hn a hc hkn]

include P in
theorem sample_limit (κ : ℝ) (a : ι) (j : HookIdx) (x : Momentum)
    (m : ℕ) (u : H) :
    ∃ y : ℂ, Tendsto (fun n : ℕ => ⟪u,J.cut m (sample C (fzStress F κ) a j x n)⟫_ℂ)
      atTop (𝓝 y) := by
  let t := max (coneSize x) 0 + 1
  have ht : 1 ≤ t := by dsimp [t]; linarith [le_max_right (coneSize x) 0]
  have hx : coneSize x < t := (le_max_left _ _).trans_lt (lt_add_one _)
  let w : J.resolution.smooth := ⟨J.cut m u,J.cut_smooth m u⟩
  obtain ⟨f,hf,rep⟩ := read_density C (fzStress F κ) a j ht w Z.fields.vacuum
  refine ⟨_,(density_limit P κ a j w Z.fields.vacuum ht hf rep hx).congr ?_⟩
  exact fun _ => cut_read C _ a _ j _ m u

#print axioms XuGap.Calibration.density_limit
#print axioms XuGap.Calibration.sample_limit

end XuGap.Calibration
