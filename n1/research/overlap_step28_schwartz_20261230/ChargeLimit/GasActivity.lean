import ChargeLimit.GasPanel

/-! Strict positivity and logarithmic oscillation for a translated plaquette cutoff near identity. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open Asymptotic (Phase form)

def activity (c : SU2 → ℝ) (z : Box × Box) :=
  c ((link (z.1 0)*link (z.2 0) * (link (z.1 1)*link (z.2 1))) *
    (link (z.1 2)*link (z.2 2) * (link (z.1 3)*link (z.2 3)))⁻¹)

lemma activity_smooth (hc : IsCutoff c) : ContDiff ℝ ∞ (activity c) := by
  obtain ⟨K⟩ := Force.collar hc
  have he : activity c = K.k ∘ (fun z => 2 * (1-localEnergy z)) := by
    funext z
    rw [activity,K.eq,Function.comp_apply,localEnergy,Force.energy]
    congr 1
    ring
  rw [he]
  exact K.smooth.comp (contDiff_const.mul (contDiff_const.sub local_smooth))

def Active (c : SU2 → ℝ) (r M : ℝ) :=
  ∀ b z : Box, ‖b‖ ≤ r → ‖z‖ ≤ r → 0 < activity c (b,z) ∧
    |Real.log (activity c (b,z)) - Real.log (activity c (b,0))| ≤ M * ‖z‖

lemma active_box (hc : IsCutoff c) : ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ Active c r M := by
  have hp : 0 < activity c 0 := by simpa [activity] using hc.one
  have hs := activity_smooth hc
  have h : ContDiffAt ℝ 1 (fun z => Real.log (activity c z)) 0 :=
    (hs.contDiffAt.log hp.ne').of_le (WithTop.coe_le_coe.mpr (le_top (a:=(1:ENat))))
  obtain ⟨K,S,hS,hl⟩ := h.exists_lipschitzOnWith
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hS (hs.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds hp)))
  refine ⟨r,max 1 (K:ℝ),hr,lt_max_of_lt_left one_pos,fun b z hb hz => ?_⟩
  have hx := he (show (b,z) ∈ closedBall (0:Box × Box) r by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]; exact max_le hb hz)
  have hy := he (show (b,(0:Box)) ∈ closedBall (0:Box × Box) r by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero]; exact max_le hb hr.le)
  have hd := hl.dist_le_mul _ hx.1 _ hy.1
  rw [Real.dist_eq,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at hd
  exact ⟨hx.2,hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end ChargeLimit.FreeHessian
