import ChargeLimit.GMFar
import ChargeLimit.GMInner

/-! Uniform integrable domination on the common region and absolute convergence of the limiting sum minus integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}

theorem majorant (hm : 0 < m) (i j : Fin 4) :
    ∃ B : Space → ℝ, Integrable B ∧
      ∀ᶠ N : ℕ+ in atTop, ∀ x, ‖low N i j m x‖ ≤ B x := by
  obtain ⟨R,D,h⟩ := far hm i j
  obtain ⟨a,ha,hs⟩ := finite_bound hm i j R
  obtain ⟨b,hb,ht⟩ := inner_coeff hm i j R
  let A := (closedBall (0:Space) R).indicator (fun _ => a+b)
  have hi : Integrable A :=
    (integrableOn_const (isCompact_closedBall (0:Space) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine ⟨fun x => A x + D * major x,hi.add (major_int.const_mul D),?_⟩
  filter_upwards [hs,ht] with N hu hv
  intro x
  have hA : 0 ≤ A x := Set.indicator_nonneg (fun _ _ => add_nonneg ha hb) _
  have hB := mul_nonneg h.nn (major_nn x)
  rw [Real.norm_eq_abs,low]
  by_cases hx : x ∈ overlap N
  · rw [Set.indicator_of_mem hx]
    rcases le_total ‖x‖ R with hr|hr
    · apply le_add_of_le_of_nonneg _ hB
      rw [show A x = a+b from Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hr) _]
      exact (abs_sub _ _).trans (add_le_add (hu _ hr) (hv _ hr))
    apply le_add_of_nonneg_of_le hA
    rw [major_outside (h.one.trans hr),← mul_div_assoc,mul_one]
    exact h.diff hr hx
  rw [Set.indicator_of_notMem hx,abs_zero]
  exact add_nonneg hA hB

theorem low_converges (hm : 0 < m) (i j : Fin 4) :
    Tendsto (fun N => ∫ x, low N i j m x) atTop (𝓝 (∫ x, remainder i j m x)) := by
  obtain ⟨B,hi,h⟩ := majorant hm i j
  exact tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun N => (low_int N i j hm).aestronglyMeasurable)
    (h.mono fun _ hN => Eventually.of_forall hN) hi (Eventually.of_forall (pointwise hm.ne' i j))

theorem remainder_int (hm : 0 < m) (i j : Fin 4) : Integrable (remainder i j m) := by
  obtain ⟨B,hi,h⟩ := majorant hm i j
  refine hi.mono' ?_ ?_
  · exact aestronglyMeasurable_of_tendsto_ae atTop (f:=fun N : ℕ+ => low N i j m)
      (fun N => (low_int N i j hm).aestronglyMeasurable)
      (Eventually.of_forall (pointwise hm.ne' i j))
  exact Eventually.of_forall fun x => le_of_tendsto (pointwise hm.ne' i j x).norm
    (h.mono fun _ hN => hN x)

end ChargeLimit.VectorLoop.MeshLimit
