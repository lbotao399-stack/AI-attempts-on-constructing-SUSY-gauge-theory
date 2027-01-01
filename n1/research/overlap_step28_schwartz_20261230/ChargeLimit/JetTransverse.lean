import ChargeLimit.JetStation

/-! A uniform second-order transverse estimate on a product ball for every smooth stationary jet. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

lemma segment {p v : ℝ × X} (hp : ‖p‖ ≤ r) (hv : ‖p+v‖ ≤ r)
    (ht : t ∈ Icc (0:ℝ) 1) : ‖line p v t‖ ≤ r := by
  have he := convex_closedBall (0:ℝ × X) r
    (show p ∈ closedBall 0 r by rwa [mem_closedBall,dist_zero_right])
    (show p+v ∈ closedBall 0 r by rwa [mem_closedBall,dist_zero_right])
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [mem_closedBall,dist_zero_right] at he
  rw [show line p v t = (1-t) • p + t • (p+v) by unfold line; module]
  exact he

lemma quadratic_bound {p v : ℝ × X} (hp : ‖p‖ ≤ r) (hv : ‖p+v‖ ≤ r)
    (h : ∀ z : ℝ × X, ‖z‖ ≤ r → ContDiffAt ℝ 2 f z ∧ ‖hessian f z‖ ≤ M)
    (hm : 0 < M) (hz : f p = 0) (hd : fderiv ℝ f p = 0) :
    |f (p+v)| ≤ M * ‖v‖^2 := by
  obtain ⟨b,hb,he⟩ := Chart.Bounds.mvt (f:=fun s => f (line p v s))
    (g:=fun s => fderiv ℝ f (line p v s) v)
    (fun s hs => first (h _ (segment hp hv hs)).1)
  have hh := segment hp hv (Ioo_subset_Icc_self hb)
  have ht : ‖p + b • v‖ ≤ r := hh
  obtain ⟨c,hc,hc'⟩ := Chart.Bounds.mvt (f:=fun s => fderiv ℝ f (line p (b • v) s) v)
    (g:=fun s => hessian f (line p (b • v) s) (b • v) v)
    (fun s hs => second (h _ (segment hp ht hs)).1 v)
  rw [Chart.start,hd,show (0 : (ℝ × X) →L[ℝ] ℝ) v = 0 from rfl,sub_zero,show line p (b • v) 1 = line p v b by simp [line]] at hc'
  rw [Chart.start,hz,sub_zero,show line p v 1 = p+v by simp [line],hc'] at he
  rw [he,pow_two,← mul_assoc]
  have hu := (h _ (segment hp ht (Ioo_subset_Icc_self hc))).2
  have hw : ‖b • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2.le
  exact (Chart.mixed _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hu hw (norm_nonneg _) hm.le) (norm_nonneg _))

end ChargeLimit.ThermalJet
