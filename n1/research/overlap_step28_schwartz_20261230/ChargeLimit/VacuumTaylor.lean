import ChargeLimit.VacuumMatrix

/-! A local Taylor limit at a stationary point, requiring smoothness only near the base point. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Vacuum
open Laplace (point Ambient)
open Tree (Tangent)
open Model (Smooth)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

lemma polynomial {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hd : HasDerivAt f 0 0)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    taylorWithinEval f 2 (ball 0 r) 0 t = f 0 + (iteratedDeriv 2 f 0 / 2)*t^2 := by
  have he (n : ℕ) (hn : (n:WithTop ENat) ≤ 2) :
      iteratedDerivWithin n f (ball 0 r) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn
      (hf.of_le hn) (mem_ball_self hr)
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,
    he 1 (by norm_num),he 2 (by norm_num),iteratedDeriv_one,hd.deriv]
  norm_num
  ring

theorem quadratic {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hd : HasDerivAt f 0 0) :
    Tendsto (fun t => (f t - f 0) / t^2) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 f 0 / 2)) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show {x | ContDiffAt ℝ 2 f x} ∈ 𝓝 0 from hf.eventually (by norm_num))
  have hs : ContDiffOn ℝ 2 f (ball 0 r) := fun x hx =>
    (show ContDiffAt ℝ 2 f x from h hx).contDiffWithinAt
  have he := (taylor_isLittleO (n:=2) (convex_ball _ r)
    (mem_ball_self hr) hs).tendsto_div_nhds_zero
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hr)] at he
  have ht := he.add_const (iteratedDeriv 2 f 0 / 2)
  rw [zero_add] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [polynomial hf hd hr,sub_zero]
  field_simp
  ring

end Vacuum

end ChargeLimit.Thermal
