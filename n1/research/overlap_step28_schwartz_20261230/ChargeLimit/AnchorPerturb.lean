import ChargeLimit.AnchorMatrix
import ChargeLimit.AnchorGridBound
import ChargeLimit.AnchorCalibration

/-! Quantitative stability under thirty scalar discrepancies, with no bound on the trial and no positivity assumption on the second list. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

variable {δ ε C : ℝ}

def Accuracy (m m' : Word → ℂ) (δ : ℝ) :=
  ∀ i, Grid (fun v => atFit m (p.probe i) v - atFit m' (p.probe i) v) (δ^2)

theorem residual_bound (hg : p.Accuracy m m' δ) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : ∀ i, ‖atFit m' (p.probe i) x‖ ≤ ε^2) (i : Fin 3) :
    ‖atFit m (p.probe i) x‖ ≤ (ε + δ*(1+6*‖x‖))^2 := by
  have h := grid_root ((p.mixed m i).sub (p.mixed m' i)) (hg i) x
  have hl := norm_sub_norm_le (atFit m (p.probe i) x) (atFit m' (p.probe i) x)
  nlinarith only [h,hl,hx i,mul_nonneg he (show 0 ≤ δ*(1+6*‖x‖) by positivity)]

theorem perturb (h : p.Bound m u C) (hg : p.Accuracy m m' δ)
    (hd : 0 ≤ δ) (hc : 12 * C * δ ≤ 1) (he : 0 ≤ ε)
    (hx : ∀ i, ‖atFit m' (p.probe i) x‖ ≤ ε^2) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ‖x - t • u‖ ≤ 2*C*(ε + δ*(1+6*‖u‖)) := by
  obtain ⟨t,ht,ha⟩ := h.2 x _ (p.residual_bound hg hd he hx)
  rw [Real.sqrt_sq (by positivity)] at ha
  have hy := norm_sub_norm_le x (t • u)
  rw [norm_smul,ht,one_mul] at hy
  have hh := mul_le_mul_of_nonneg_left hy (mul_nonneg h.1.le hd)
  have hm := mul_le_mul_of_nonneg_right hc (norm_nonneg (x - t • u))
  exact ⟨t,ht,by linarith only [ha,hh,hm]⟩

variable {ι : Type} {l : Filter ι} {M : ι → Word → ℂ}

theorem accuracy_eventually (hm : Screen.Wordwise l M m) (hδ : 0 < δ) :
    ∀ᶠ i in l, p.Accuracy m (M i) δ := by
  refine eventually_all.mpr fun j => ?_
  have hv (v : Fit) : ∀ᶠ i in l, ‖atFit m (p.probe j) v - atFit (M i) (p.probe j) v‖ ≤ δ^2 := by
    have ht := Metric.tendsto_nhds.mp (moving hm (tendsto_const_nhds (x:=v)) (p.probe j))
      (δ^2) (by positivity)
    filter_upwards [ht] with i hi
    rw [← dist_eq_norm,dist_comm]
    exact hi.le
  have ht := eventually_all.mpr fun a : Fin 3 => eventually_all.mpr fun b : Fin 3 =>
    (hv (e a + e b)).and (hv (e a + Complex.I • e b))
  filter_upwards [hv 0,eventually_all.mpr fun a : Fin 3 => hv (e a),ht] with i h₀ h₁ h₂
  exact ⟨h₀,h₁,fun a b _ => h₂ a b⟩

end Port

end ChargeLimit.Stability
