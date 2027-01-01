import ChargeLimit.BoxOuter
import ChargeLimit.BoxIntegral

/-! The full mass differs from its local part by a tail measured against the same model at half scale. -/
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

lemma local_below (D : Window E) (Y : Model C A q) (ht : 0 < t) :
    localMass D A q t ≤ total A q t := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
  exact integral_mono (local_int D Y _) (damped_int Y _) fun x =>
    mul_le_of_le_one_left (positive_damped Y _ x) (D.cut_le x)

lemma volume_factor (E : Type) [Fintype E] :
    (2:ℝ)^dim E ≤ Real.exp (3 * (Fintype.card E:ℝ)) := by
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Asymptotic.dimension]
  push_cast
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Fintype.card E))]

include H Y in
lemma global_hi (ht : 0 < t) :
    total A q t ≤ localMass D A q t +
      Real.exp (3*(Fintype.card E:ℝ) - penalty G C*t^2*ρ^2) * total A q (t/2) := by
  have hd := local_int D Y t
  have hf := damped_int Y (t/2)
  let k := Real.exp (-(penalty G C*t^2*ρ^2))
  have hh := integral_mono (damped_int Y t) (hd.add (hf.const_mul k)) (suppress H Y t)
  simp only [Pi.add_apply] at hh
  rw [integral_add hd (hf.const_mul k),integral_const_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (pow_pos ht (dim E)).le).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hm := integral_nonneg (μ:=law E) (f:=Asymptotic.damped A q (t/2)) (positive_damped Y (t/2))
  rw [sub_eq_add_neg,Real.exp_add,total]
  have hp : 0 ≤ k := (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (volume_factor E) hp)
    (mul_nonneg (pow_pos (half_pos ht) _).le hm))
  rw [div_pow]
  exact le_of_eq (by unfold k; field_simp)

end ChargeLimit.Saddle
