import ChargeLimit.AdapterGenerator
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A nonzero logarithmic derivative on the positive-density set, without logging through a zero. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

open Equation (slopeWeight real_deriv)
variable {w : Weight N} {r : Bool} {e : Edge N}

lemma motion (hw : Smooth (fun U => (w.density U : ℂ))) (r : Bool) (e : Edge N)
    (a : Fin 3) (U : GaugeField (N*2)) (t : ℝ) :
    HasDerivAt (fun s => w.density (flow r e a s U))
      (slopeWeight r w e a (flow r e a t U)).re t := by
  have h₀ := real_deriv r e a hw (flow r e a t U)
  rw [← sub_self t] at h₀
  have h := HasDerivAt.comp_sub_const t t h₀
  simpa only [flow,← Equation.turn_add,sub_add_cancel] using h

theorem falls (hw : Smooth (fun U => (w.density U : ℂ))) (h₀ : 0 < w.density U)
    {t : ℝ} (ht : 0 < t) (hz : w.density (flow r e a t U) = 0) :
    ∃ s ∈ Set.Ioo 0 t, 0 < w.density (flow r e a s U) ∧
      score r w e a (flow r e a s U) < 0 := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope
    (fun u => w.density (flow r e a u U)) (fun u => (slopeWeight r w e a (flow r e a u U)).re)
    ht (w.continuous.comp (Equation.turn_cont _ _ _ _)).continuousOn
    (fun u _ => motion hw r e a U u)
  rw [Equation.flow_zero,hz,sub_zero,zero_sub,← Equation.undivided r e a hw,
    ← Complex.ofReal_mul,Complex.ofReal_re] at he
  have hp : w.density (flow r e a s U) * score r w e a (flow r e a s U) < 0 :=
    he.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos h₀) ht)
  refine ⟨s,hs,?_,?_⟩
  · exact lt_of_le_of_ne (w.nonneg _) fun h => by rw [← h,zero_mul] at hp; exact lt_irrefl _ hp
  exact lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg (w.nonneg _) h)) hp)

end ChargeLimit.Adapter
