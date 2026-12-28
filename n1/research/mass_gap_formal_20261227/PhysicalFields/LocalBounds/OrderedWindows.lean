import LocalBounds.WindowAlgebra
import LocalBounds.RawLimits
import LocalBounds.WindowControl
/-! Before restoring the scalar shift, the ordered words obey a
single polynomial order for every compact interval of log radii.
Only the start of the time-window sequence depends on that interval. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H
open Displace.Terms UniformGradient
variable {g : Generators m} {Λ : Type*} {F : PointFamily m Λ}
    {q : Charges g F.grade} {ℓ : Fin 4 → Λ} {w : Momentum} {v : ℂ}

theorem Compose.integer_band_growth {C : ℝ} (hC : 0 ≤ C) (d k : ℕ) :
    C * (1+((k:ℝ)+1))^d ≤ C * 2^d * (1+(k:ℝ))^d := by
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) _) hC

theorem Compose.window_single (g : Generators m)
    (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re) (A : Point s) (x : ℝ → Spacetime) :
    windowOrders s (fun t j => siteRead g pos A j (x t)) := by
  let Y (t : ℝ) (k : ℕ) := (m.tr ((k:ℝ)+1)).orbit (A.block ((k:ℝ)+1)) (x t)
  refine ⟨A.order,Y,fun t k => site_cut_limit g pos A (by positivity) (x t),?_⟩
  intro b _
  refine ⟨A.cost * 2^A.order,fun t _ => ⟨mul_nonneg A.nonneg (by positivity),fun k => ?_⟩⟩
  exact ((m.tr ((k:ℝ)+1)).bound _ _).trans
    ((A.bound (by positivity)).trans (integer_band_growth A.nonneg A.order k))

theorem Compose.window_ordered (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (ℓ : Fin 4 → Λ) (i : Fin 8) :
    windowOrders s (fun t => orderedWord g q.positive F
      (ℓ (siteTag i false)) (ℓ (siteTag i true)) w (Real.exp (-t))) := by
  let R (t : ℝ) := orderedWord g q.positive F
    (ℓ (siteTag i false)) (ℓ (siteTag i true)) w (Real.exp (-t))
  have a (t : ℝ) (k : ℕ) : ∃ X, Tendsto (fun j => cutAt s ((k:ℝ)+1) (R t j)) atTop (𝓝 X) :=
    basis_ordered_limit (q:=q) loc hw hu ℓ (by positivity) i (Real.exp_pos (-t))
  choose Y hY using a
  obtain ⟨d,hd⟩ := inward_order g q.positive loc hw hu ℓ
  refine ⟨d,Y,hY,?_⟩
  intro b _
  obtain ⟨j,hj⟩ := rayFloor_small (Real.exp_pos (-b))
  obtain ⟨K,hK⟩ := hd j
  refine ⟨K * 2^d,fun t ht => ?_⟩
  have hr : rayFloor j ≤ Real.exp (-t) :=
    hj.trans (Real.exp_le_exp.mpr (neg_le_neg (le_trans (le_abs_self t) ht)))
  have h := hK i (Real.exp (-t)) hr
  refine ⟨mul_nonneg h.1 (by positivity),fun k => ?_⟩
  have L : Tendsto (fun l => cutAt s ((k:ℝ)+1) (R t (j+l))) atTop (𝓝 (Y t k)) :=
    (hY t k).comp (show Tendsto (fun l : ℕ => j+l) atTop atTop from
      tendsto_atTop_mono (fun l => Nat.le_add_left l j) tendsto_id)
  refine le_of_tendsto L.norm (Eventually.of_forall fun l => ?_)
  exact ((h.2 ((k:ℝ)+1) (by positivity)).2 l).trans (integer_band_growth h.1 d k)

#print axioms XuGap.Compose.integer_band_growth
#print axioms XuGap.Compose.window_single
#print axioms XuGap.Compose.window_ordered
end XuGap
