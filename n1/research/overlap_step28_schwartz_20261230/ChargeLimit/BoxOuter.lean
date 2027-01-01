import ChargeLimit.BoxDensity

/-! The exterior of the local chart is controlled by a whole-fiber integral at a quarter of the inverse coupling. -/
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

open Asymptotic (damped damped_cont)

def penalty (G : Geometry) (C : Constants) := (3/4) * ((G.b/2)^2 / C.K)

lemma penalty_pos (G : Geometry) (C : Constants) : 0 < penalty G C :=
  mul_pos (by norm_num) (div_pos (pow_pos (half_pos G.pos) _) C.large)

lemma positive_damped (Y : Model C A q) (t : ℝ) (x : Links E) : 0 ≤ damped A q t x :=
  mul_nonneg (Y.nn x) (Real.exp_pos _).le

include H Y in
lemma suppress (t : ℝ) (x : Links E) :
    damped A q t x ≤ D.localPart A q t x +
      Real.exp (-(penalty G C*t^2*ρ^2)) * damped A q (t/2) x := by
  by_cases h : D.cut x = 1
  · rw [Asymptotic.Window.localPart,h,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (positive_damped Y _ _))
  have hb := D.beyond Y.phase h
  rw [Asymptotic.Window.far,H.radius,Y.fixed] at hb
  have he := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3/4*t^2)
  apply le_add_of_nonneg_of_le (mul_nonneg (D.cut_nonneg _) (positive_damped Y _ _))
  rw [damped,damped,mul_left_comm (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Y.nn _)
  rw [Real.exp_le_exp,penalty]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma damped_int (Y : Model C A q) (t : ℝ) : Integrable (damped A q t) (law E) :=
  (damped_cont Y.phase.cont Y.cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma local_int (D : Window E) (Y : Model C A q) (t : ℝ) :
    Integrable (D.localPart A q t) (law E) :=
  (D.local_cont Y.phase.cont Y.cont _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def total (A q : Links E → ℝ) (t : ℝ) := t^dim E * ∫ x, damped A q t x ∂law E

end ChargeLimit.Saddle
