import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Differentiation on one link with Haar measure. The other links are fixed. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace XuGap.Sprint03

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A motion preserving the reference measure. The density is kept outside it. -/
structure Motion (μ : Measure Ω) where
  act : ℝ → Ω → Ω
  start : ∀ x, act 0 x = x
  cont : ∀ t, Continuous (act t)
  pres : ∀ t, MeasurePreserving (act t) μ μ

/-- For a private link, use left multiplication by a curve based at the identity. -/
def haarLeft {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MeasurableSpace G] [MeasurableMul G] (ν : Measure G) [ν.IsMulLeftInvariant]
    (γ : ℝ → G) (hγ : γ 0 = 1) : Motion ν where
  act t x := γ t * x
  start x := by rw [hγ, one_mul]
  cont t := continuous_const.mul continuous_id
  pres t := measurePreserving_mul_left ν (γ t)

/-- Two continuous functions related by differentiation along the motion. -/
structure Along (X : Motion μ) (f g : Ω → ℝ) : Prop where
  val : Continuous f
  vel : Continuous g
  diff : ∀ x t, HasDerivAt (fun r => f (X.act r x)) (g (X.act t x)) t

variable {X : Motion μ} {f g h k : Ω → ℝ}

theorem compact_L1 (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [BorelSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ] in
theorem Along.mul (a : Along X f g) (b : Along X h k) :
    Along X (fun x => f x * h x) (fun x => g x * h x + f x * k x) :=
  ⟨a.val.mul b.val, (a.vel.mul b.val).add (a.val.mul b.vel),
    fun x t => (a.diff x t).mul (b.diff x t)⟩

theorem Along.integral_zero (a : Along X f g) : (∫ x, g x ∂μ) = 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn a.vel.continuousOn
  have hi (t : ℝ) : (∫ x, f (X.act t x) ∂μ) = ∫ x, f x ∂μ := by
    calc
      _ = ∫ x, f x ∂Measure.map (X.act t) μ :=
        (integral_map (X.pres t).measurable.aemeasurable a.val.aestronglyMeasurable).symm
      _ = _ := by rw [(X.pres t).map_eq]
  have q := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := (0 : ℝ)) (F := fun t x => f (X.act t x))
    (F' := fun t x => g (X.act t x)) (bound := fun _ => C)
    (show (0 : ℝ) < 1 by norm_num)
    (Eventually.of_forall fun t => (a.val.comp (X.cont t)).aestronglyMeasurable)
    (compact_L1 μ (a.val.comp (X.cont 0))) (a.vel.comp (X.cont 0)).aestronglyMeasurable
    (Eventually.of_forall fun x t _ => hC (X.act t x) (Set.mem_univ _))
    (integrable_const _) (Eventually.of_forall fun x t _ => a.diff x t)).2
  simp_rw [hi, X.start] at q
  exact q.unique (hasDerivAt_const _ _)

theorem Along.ibp (a : Along X f g) (b : Along X h k) :
    (∫ x, f x * k x ∂μ) = -(∫ x, g x * h x ∂μ) := by
  have eq := (a.mul b).integral_zero
  rw [integral_add (compact_L1 μ (a.vel.mul b.val)) (compact_L1 μ (a.val.mul b.vel))] at eq
  linarith

theorem twice (a : Along X f g) (b : Along X h k) {d e : Ω → ℝ}
    (aa : Along X g d) (bb : Along X k e) :
    (∫ x, f x * e x ∂μ) = ∫ x, d x * h x ∂μ := by
  rw [a.ibp bb, aa.ibp b, neg_neg]

end XuGap.Sprint03
#print axioms XuGap.Sprint03.Motion
#print axioms XuGap.Sprint03.Along
#print axioms XuGap.Sprint03.haarLeft
#print axioms XuGap.Sprint03.compact_L1
#print axioms XuGap.Sprint03.Along.mul
#print axioms XuGap.Sprint03.Along.integral_zero
#print axioms XuGap.Sprint03.Along.ibp
#print axioms XuGap.Sprint03.twice
