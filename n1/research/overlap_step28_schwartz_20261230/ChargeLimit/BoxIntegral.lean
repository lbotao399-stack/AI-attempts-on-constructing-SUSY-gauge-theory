import ChargeLimit.BoxEnclose
import ChargeLimit.BoxPower

/-! A dimension-explicit comparison for the localized integral on finite products of SU(2). -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Asymptotic (Window)
variable {C : Constants} {G : Geometry} {D : Window E}

variable (H : Fits G ρ D) (Y : Model C A q)

def localMass (D : Window E) (A q : Links E → ℝ) (t : ℝ) :=
  t^dim E * ∫ x, D.localPart A q t x ∂law E

include H Y in
lemma integral_hi (hr : 0 < ρ) (hs : ρ ≤ C.r) (hd : drift G C*ρ ≤ 1/2) (ht : 0 < t) :
    localMass D A q t ≤ centerMass D A q * Real.exp (expense G C * (Fintype.card E:ℝ) * ρ) := by
  have hp : 0 < 1-drift G C*ρ := by linarith only [hd]
  have he := integral_mono (rescaled_int D Y ht)
    ((heat_integrable Y.phase hp).const_mul _) (upper H Y hs ht)
  rw [integral_const_mul,mass A hp,D.dilation Y.phase.cont Y.cont ht] at he
  apply he.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (power_hi E hr hd))
    (center_pos D Y).le)
  rw [Real.exp_add,centerMass]
  exact le_of_eq (by ring)

include H Y in
lemma integral_lo (hr : 0 < ρ) (hs : ρ ≤ C.r) (ht : 0 < t) :
    centerMass D A q * Real.exp (-(expense G C * (Fintype.card E:ℝ) * ρ)) ≤
      localMass D A q t + centerMass D A q *
        Real.exp (3*(Fintype.card E:ℝ) - loss G C*t^2*ρ^2) := by
  have hp := add_pos one_pos (mul_pos (drift_pos G C) hr)
  have hz := half_pos (one_pos (α:=ℝ))
  let k := D.w 0 * q 1 * Real.exp (-budget C E ρ)
  have hm := (heat_integrable Y.phase hz).const_mul (k * Real.exp (-(loss G C*t^2*ρ^2)))
  have hq := rescaled_int D Y ht
  have hh := integral_mono ((heat_integrable Y.phase hp).const_mul k)
    (hq.add hm) (floor H Y hr hs ht)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,mass A hp,integral_add hq hm,integral_const_mul,
    mass A hz,D.dilation Y.phase.cont Y.cont ht] at hh
  have hx := (center_pos D Y).le
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (power_lo E G C hr)) hx).trans
    (le_trans ?_ (hh.trans (add_le_add le_rfl ?_)))
  · rw [Real.exp_add,centerMass]
    unfold k
    exact le_of_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub (half_cost E C hr) (le_refl (loss G C*t^2*ρ^2)))) hx)
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,centerMass]
  unfold k
  exact le_of_eq (by ring)

end ChargeLimit.Saddle
