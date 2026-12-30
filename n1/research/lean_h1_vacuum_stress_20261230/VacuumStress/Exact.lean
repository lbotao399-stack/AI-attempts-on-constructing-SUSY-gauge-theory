import VacuumStress.Recovery

/-! Arbitrarily small projected vacuum errors imply exact charge action on every cleared local test, including all stages of any finite sampling schedule. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable {U : SpinStress V} {K : TensorBasis V} {z : ℕ → Momentum}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (he : ∀ x y, SingleParity F false (U x y)) (hd : F.stressConserved U)
    (cover : pointLabels C) (hz : DenseRange z)

theorem cleared {x : Momentum} {t : ℝ} (ht : clearance x < t) : 1 ≤ t := by
  unfold clearance at ht
  linarith [norm_nonneg x]

include P he hd in
theorem vacuum_zero (h : C.translationLimit U) (a : ι) (j : HookIdx)
    {x : Momentum} {n : ℕ} (hn : clearance x < (n : ℝ)) :
    sample C U a j x n = 0 := by
  have w : StressNormalization C U := ⟨he,hd,h⟩
  have t := w.exact_charge P (localSample_compact x n) (sample_support x n) hn (cleared hn) a j
  rw [MultipletChart.measuredStress,← sub_eq_zero,← map_sub] at t
  unfold sample columnError wallError
  rw [t,LinearMap.zero_apply]
  rfl

include P he hd cover hz in
theorem from_cuts (h : cutTests C U K z) : C.translationLimit U := by
  intro a g hg j d _ x y
  obtain ⟨r,hr⟩ := cone_of_compact hg
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn hn'
  rw [exact_local P he hd cover hz h a hg hr hn hn' j]

include P he hd cover hz in
theorem cut_iff : cutTests C U K z ↔ C.translationLimit U := by
  refine ⟨from_cuts P he hd cover hz,?_⟩
  intro h p k j i m ε hε N
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (clearance (z i))))).exists
  refine ⟨n,hn,?_⟩
  rw [vacuum_zero P he hd h _ _ hn',map_zero,norm_zero]
  exact hε

#print axioms XuGap.VacuumStress.cleared
#print axioms XuGap.VacuumStress.vacuum_zero
#print axioms XuGap.VacuumStress.from_cuts
#print axioms XuGap.VacuumStress.cut_iff

end XuGap.VacuumStress
