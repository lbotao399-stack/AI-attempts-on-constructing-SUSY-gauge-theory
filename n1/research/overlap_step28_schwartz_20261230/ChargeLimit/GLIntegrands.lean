import ChargeLimit.GLRegions

/-! Integrability before the regulator is removed and continuity of the normalized massive cap. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

lemma Regular.cont (hp : Regular P) (hu : p ∈ chart) : ContinuousAt P p :=
  (hp _ _ _ (chart_safe hu)).continuousAt

lemma raw_cont (i j : Fin 4) (hL : 0 < L) : Continuous (raw i j L) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : Safe 1 (1/L) x := Or.inl (by positivity)
  exact (base_smooth i j hs).continuousAt.comp (f:=fun v : Space => ((1:ℝ),1/L,v)) (by fun_prop)

lemma raw_int (i j : Fin 4) (hL : 0 < L) : IntegrableOn (raw i j L) zone :=
  (raw_cont i j hL).continuousOn.integrableOn_compact zone_compact

lemma cap_cont (hp : Regular P) : Continuous (cap P) := by
  have ht : Continuous (fun x : Space => ((0:ℝ),rel 1 x,ray 1 x)) :=
    continuous_const.prodMk (point_cont zero_lt_one).snd
  apply Continuous.div _ ((point_cont zero_lt_one).fst.pow 4)
    (fun x => pow_ne_zero _ (rad_pos zero_lt_one x).ne')
  exact continuous_iff_continuousAt.mpr fun x =>
    (hp.cont (origin_chart zero_lt_one x)).comp (f:=fun y : Space => ((0:ℝ),rel 1 y,ray 1 y))
      ht.continuousAt

lemma approx_int (i j : Fin 4) (hL : 0 < L) :
    IntegrableOn (approx (profile i j) L) zone := by
  have he : approx (profile i j) L = fun x => raw i j L x - L^4 * cap (profile i j) (L • x) := by
    funext x
    rw [raw_split i j hL,add_sub_cancel_right]
  rw [he]
  have ht := raw_cont i j hL
  have hc := cap_cont (regular i j)
  exact ContinuousOn.integrableOn_compact zone_compact (by fun_prop)

end ChargeLimit.VectorLoop
