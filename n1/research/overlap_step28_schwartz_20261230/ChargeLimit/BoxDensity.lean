import ChargeLimit.BoxWeight
import ChargeLimit.BoxGaussian

/-! Upper and lower Gaussian envelopes for the true scaled integrand on the plateau and its support. -/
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

include H Y in
lemma amp_nonneg (u : Space E) : 0 ≤ D.amp q u := by
  by_cases hu : u ∈ D.U
  · have ht : ‖u‖ ≤ 1 := by
      rw [Asymptotic.Window.U,mem_closedBall,dist_zero_right] at hu
      exact hu.trans H.small
    rw [Asymptotic.Window.amp,indicator_of_mem hu,Asymptotic.Window.factor,H.jac u]
    exact mul_nonneg (mul_nonneg D.live.le (LocalHaar.positive ht).le)
      (mul_nonneg (D.cut_nonneg _) (Y.nn _))
  rw [Asymptotic.Window.amp,indicator_of_notMem hu]

include H Y in
lemma upper (hs : ρ ≤ C.r) (ht : 0 < t) (u : Space E) :
    D.rescaled A q t u ≤ D.w 0 * q 1 * Real.exp (budget C E ρ) * heat A (1-drift G C*ρ) u := by
  let z := t⁻¹ • u
  have hj := D.live
  have hq := Y.live
  by_cases he : D.amp q z = 0
  · rw [Asymptotic.Window.rescaled,he,zero_mul,heat]
    positivity
  obtain ⟨hu,hv⟩ := D.near he
  have hz := H.near _ hu hv
  have h₁ : D.amp q z ≤ D.w 0 * q 1 * Real.exp (budget C E ρ) := by
    have h₂ := (weighted H Y hs hz).2
    rw [Asymptotic.Window.amp,indicator_of_mem hu,Asymptotic.Window.factor,
      mul_left_comm (D.w z)]
    exact (mul_le_of_le_one_left
      ((show 0 ≤ D.w 0 * q 1 * Real.exp (-budget C E ρ) by positivity).trans
        (weighted H Y hs hz).1)
      (D.cut_le _)).trans h₂
  exact mul_le_mul h₁ (squeeze H Y hs ht hz).2 (Real.exp_pos _).le (by positivity)

include H Y in
lemma inner (hs : ρ ≤ C.r) (ht : 0 < t) (hu : ‖t⁻¹ • u‖ ≤ G.p*ρ) :
    D.w 0 * q 1 * Real.exp (-budget C E ρ) * heat A (1+drift G C*ρ) u ≤
      D.rescaled A q t u := by
  obtain ⟨hm,hc⟩ := H.plateau _ hu
  have hz := H.near _ hm (D.where_cut (by rw [hc]; exact one_ne_zero))
  have hn := amp_nonneg H Y (t⁻¹ • u)
  refine mul_le_mul ?_ (squeeze H Y hs ht hz).1 (Real.exp_pos _).le hn
  rw [Asymptotic.Window.amp,indicator_of_mem hm,Asymptotic.Window.factor,hc,one_mul]
  exact (weighted H Y hs hz).1

end ChargeLimit.Saddle
