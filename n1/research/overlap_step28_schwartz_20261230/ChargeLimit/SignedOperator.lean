import ChargeLimit.SignedWindow
import ChargeLimit.VertexMix

/-! Volume-free bounds for the transverse fermionic and full response forms. -/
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

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {B w : ι → ℝ}
  {U : (i : ι) → GaugeField (n i)}

open Fluctuation (gaugeForm response)
open Chart.Coordinates (total_small total_smul total_nonneg)
variable {τ : ι → ℝ} {X : (i : ι) → Tree.Links (n i)}

open Fluctuation (rateShift signedRateShift signedForm loopSecant signedSecant)
open Thermal.Vacuum (curvature)

open FreeHessian (Mix)

def fermion (c : SU2 → ℝ) (N : ℕ+) := gaugeForm c N - signedForm c N

lemma fermion_eq (hc : IsCutoff c) (A : Tree.Links N) :
    fermion c N A A = 2 * curvature (opposite N) (Tree.lift A) := by
  obtain ⟨h₁,h₂⟩ := Fluctuation.diagonal hc A
  rw [fermion,sub_apply,sub_apply]
  linarith only [h₁,h₂]

theorem fermion_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : SU2 → ℝ}, IsCutoff c → ∀ N : ℕ+, Mix (fermion c N) K := by
  obtain ⟨T⟩ := Massless.uniform
  have hr := T.pos
  refine ⟨2*(2/T.radius)^2,by positivity,?_⟩
  intro c hc N
  apply FreeHessian.polar
  · intro A B
    obtain ⟨h₁,h₂⟩ := Fluctuation.symmetric hc A B
    simp only [fermion,sub_apply,h₁,h₂]
  intro A
  rw [fermion_eq hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.curvature_bound _ A) (by norm_num)

theorem signed_bound (hc : IsCutoff c) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ+, Mix (signedForm c N) K := by
  obtain ⟨C,hc',h⟩ := FreeHessian.gauge_bound hc
  obtain ⟨D,hd,k⟩ := fermion_bound
  refine ⟨C+D,add_pos hc' hd,fun N A B => ?_⟩
  have he : signedForm c N A B = gaugeForm c N A B - fermion c N A B := by
    simp [fermion]
  rw [he,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h N A B) (k hc N A B))

end ChargeLimit.Saddle
