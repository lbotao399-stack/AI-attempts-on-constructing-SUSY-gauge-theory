import ChargeLimit.HaarDensity

/-! The density is continuous on the closed smaller chart and strictly positive at the center. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

namespace Regular.Core
variable {P : Regular E} (D : P.Core) {f : Links E → ℝ}

lemma raw_cont : ContinuousOn D.raw P.U := by
  obtain ⟨C,hC⟩ := (compact_product P).exists_bound_of_continuousOn D.kernel_on
  refine continuousOn_of_dominated (μ:=(law E).restrict P.S)
    (F:=fun u x => D.kernel x u) (bound:=fun _ => C)
    (fun u hu => (D.kernel_fixed hu).aestronglyMeasurable measurableSet_closedBall)
    ?_ (integrable_const C) ?_
  · intro u hu
    filter_upwards [ae_restrict_mem (μ:=law E) (s:=P.S) measurableSet_closedBall] with x hx
    exact hC (x,u) ⟨hx,hu⟩
  filter_upwards [ae_restrict_mem (μ:=law E) (s:=P.S) measurableSet_closedBall] with x hx
  intro u hu
  exact ((D.kernel_cont hx hu).comp (f:=fun v => (x,v)) (x:=u)
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

lemma density_cont : ContinuousOn D.density P.U := D.raw_cont.div_const _

lemma density_pos : 0 < D.density 0 := by
  apply div_pos _ D.normal_pos
  have h0 : (0:Space E) ∈ P.U := mem_closedBall_self P.pos.le
  have hi : IntegrableOn (fun x => D.kernel x 0) P.S (law E) :=
    (D.kernel_fixed h0).integrableOn_compact (isCompact_closedBall _ _)
  have hn (x : Links E) : 0 ≤ D.kernel x 0 := mul_nonneg (abs_nonneg _) (le_max_right _ _)
  have hp : 0 < D.kernel 1 0 := by
    simp only [kernel,jac_one,one_mul,k,shift,put_zero,inv_one,get_one,norm_zero,sub_zero]
    exact D.pos.trans_le (le_max_left _ _)
  rw [raw,integral_pos_iff_support_of_nonneg hn hi,Measure.restrict_apply' measurableSet_closedBall]
  refine Measure.measure_pos_of_mem_nhds (x:=(1:Links E)) _ ?_
  have hs : P.S ∈ 𝓝 (1:Links E) := closedBall_mem_nhds _ P.pos
  have ht := D.kernel_at (mem_closedBall_self P.pos.le) h0
  filter_upwards [ht.eventually (lt_mem_nhds hp),hs] with x hx hx'
  exact ⟨hx.ne',hx'⟩

end Regular.Core

end ChargeLimit.LocalHaar
