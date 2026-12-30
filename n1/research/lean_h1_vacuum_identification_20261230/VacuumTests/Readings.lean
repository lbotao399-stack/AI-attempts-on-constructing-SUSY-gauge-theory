import VacuumTests.Combination

/-! A compact source on the original smooth domain evaluates the translated point form, also for inhomogeneous lists. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz
variable (Z : ContinuumSector J Λ ι) (a b : J.resolution.smooth)

theorem source_cont (c : ι →₀ ℂ) :
    Continuous (fun z => labelValue Z (J.translate (-z) a) (J.translate (-z) b) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | single i d =>
    simp only [labelValue,Finsupp.linearCombination_single,smul_eq_mul,Z.read_origin]
    exact continuous_const.mul ((Z.fields.form i).continuous a b)

theorem source_eval {f : SpaceTest} (hf : HasCompactSupport ⇑f) (c : ι →₀ ℂ) :
    ⟪a,smear Z f c b⟫_ℂ =
      ∫ z, f z * labelValue Z (J.translate (-z) a) (J.translate (-z) b) c := by
  have hi (d : ι →₀ ℂ) : Integrable (fun z =>
      f z * labelValue Z (J.translate (-z) a) (J.translate (-z) b) d) :=
    (f.continuous.mul (source_cont Z a b d)).integrable_of_hasCompactSupport
    hf.mul_right
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,inner_add_right,mul_add,hx,hy]
    rw [integral_add (hi x) (hi y)]
  | single i d =>
    have e : ⟪a,(Z.fields.smear i f).act b⟫_ℂ =
        ∫ z, f z * (Z.fields.form i).read z a b := Z.fields.sample i f hf a b
    simp only [smear,labelValue,Finsupp.linearCombination_single,LinearMap.smul_apply,
      inner_smul_right,smul_eq_mul,Z.read_origin,e]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    exact mul_left_comm _ _ _

#print axioms XuGap.VacuumTests.source_cont
#print axioms XuGap.VacuumTests.source_eval

end XuGap.VacuumTests
