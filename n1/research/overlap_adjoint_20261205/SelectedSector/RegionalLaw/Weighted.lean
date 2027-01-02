import WilsonMoment.Tail

/-! Weighted Fubini on the same pair of physical link arrays. Integrability of the incoming density suffices because the test is continuous on the compact link space. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)

theorem mul {f : Config n → ℝ} (hf : Integrable f (linkMeasure n))
    {v : Config n → ℝ} (hv : Continuous v) :
    Integrable (fun U => f U * v U) (linkMeasure n) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  exact hf.mul_bdd (c:=C) hv.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x (Set.mem_univ _))

variable {f : Config n → ℝ} (hf : Integrable f (linkMeasure n))
    {v : Config m → ℝ} (hv : Continuous v)

include law hf hv in
theorem joint :
    Integrable (fun z : Config n × Config m => P z.1 z.2 * f z.1 * v z.2)
      ((linkMeasure n).prod (linkMeasure m)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  exact (BlockNoise.both P law f hf).mul_bdd (c:=C)
    (hv.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => hC z.2 (Set.mem_univ _))

include law hf hv in
theorem weighted :
    (∫ V, push P f V * v V ∂linkMeasure m) =
      ∫ U, f U * (∫ V, P U V * v V ∂linkMeasure m) ∂linkMeasure n := by
  haveI := BlockNoise.finite n
  haveI := BlockNoise.finite m
  have a := integral_integral_swap (f:=fun U V => P U V * f U * v V)
    (joint P law hf hv)
  refine Eq.trans ?_ (a.symm.trans ?_)
  · exact integral_congr_ae (Eventually.of_forall fun V =>
      (integral_mul_const (v V) (fun U => P U V * f U)).symm)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun V => by dsimp; ring)

include law hf hv in
theorem averaged :
    Integrable (fun U => f U * (∫ V, P U V * v V ∂linkMeasure m)) (linkMeasure n) := by
  haveI := BlockNoise.finite m
  refine (joint P law hf hv).integral_prod_left.congr (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun V => by dsimp; ring)

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.mul
#print axioms XuGap.RegionalLaw.joint
#print axioms XuGap.RegionalLaw.weighted
#print axioms XuGap.RegionalLaw.averaged
