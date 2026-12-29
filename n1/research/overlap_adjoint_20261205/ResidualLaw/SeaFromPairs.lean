import ResidualLaw.SeaOriginalMoment

/-! Use the original undivided two-field bound at each replaced
position. Cancellation of the same vacuum takes place only after
the ordered signs and the contact factor are restored. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω : Type*} [MeasurableSpace Ω]
    (s : ActualU1ResidualStage) (μ : Measure Ω)
    (links : Ω → s.reference.gaugeConfig) (hl : Measurable links)
local notation "R" => s.reference
local notation "ν" => sea s.reference μ links s.mass

open OriginalMeasure.Occupied hiding heights

variable (d : ℕ) (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)
    (hz : ∀ j, Measurable fun ω => z ω j)
    (hz' : ∀ j, Measurable fun ω => z' ω j)
    (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
    (hk : ∀ p i j (a : Ω → ℝ), Measurable a →
      Measurable fun ω => k p ω (a ω) i j)

variable {τ : Type*} [DecidableEq τ]
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (hc : ∀ p q (f g : Ω → Fin d → ℝ), Measurable f → Measurable g →
      MeasurableSet {ω | cell p ω (f ω) = cell q ω (g ω)})
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ)
    (hw : ∀ p (f : Ω → Fin d → ℝ), Measurable f →
      Measurable fun ω => w p ω (f ω))
    (t : Ω → Finset τ)
    (cover : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
        cell p ω f ∈ t ω)

variable (hp : Measure.map links μ = linkMeasure s.reference.geometry.n)
    (hr : 0 < s.rho)
    {A W : ℝ} (ha : 0 ≤ A) (hW : 0 ≤ W)
    (bound : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 → ∀ j,
      rowSize (z ω j) ≤ A ∧ rowSize (z' ω j) ≤ A)
    (M : Fin (2*d) → ℝ) (hm : ∀ j, 0 ≤ M j)
    (weight : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
        ‖w p ω f‖ ≤ W)

include hl hz hz' hp hr bound in
theorem sea_differences_integrable (j : Fin (2*d)) :
    Integrable (fun ω => rowDifference s links d z z' j ω ^ 2) ν := by
  refine sea_history_strength s μ links hl hp hr (fun ω => z ω j - z' ω j)
    ((hz j).sub (hz' j)) (A:=2*A) ?_
  exact fun ω h => sea_size_difference _ _ (bound ω h j).1 (bound ω h j).2

include hl hz hz' hk hc hw cover hp hr ha hW bound hm weight in
theorem sea_measured_rows
    (he : ∀ j, (∫ ω, rowDifference s links d z z' j ω ^ 2 ∂ν) ≤ (M j)^2) :
    Integrable (flagError s links d z z' k cell w t) ν ∧
      (∫ ω, flagError s links d z z' k cell w t ω ∂ν) ≤ rowFactor s d W A * ∑ j, M j :=
  sparse_rows s μ links d z z' hl hp hr hW ha bound M hm
    (sea_differences_integrable s μ links hl d z z' hz hz' hp hr bound) he
    k cell w t cover weight (sea_flag_error_borel s μ links hl d z z' hz hz' k hk cell hc w hw t cover)

variable (l : Fin (2*d) → Ω → Line s.reference.geometry.n)
    (eq : ∀ j ω, z ω j - z' ω j = (l j ω).row)
    (F P : Fin (2*d) → ℝ)
    (hb : ∀ j ω, gaugeDensity s.reference.beta (links ω) ≠ 0 → rowSize (l j ω).row ≤ F j)
    (pair : ∀ j, (∫ ω, sea_original_pair s links (l j) ω ∂μ) ≤ P j)
    (major : ∀ j, (F j)^2 + (1+s.mass)/s.mass * P j ≤ (M j)^2)

include hl hz hz' hp hr eq hb pair major in
theorem sea_position_moment (j : Fin (2*d)) :
    (∫ ω, rowDifference s links d z z' j ω ^ 2 ∂ν) ≤ (M j)^2 := by
  have a : Measurable fun ω => (l j ω).row := by
    simp_rw [← eq j]
    exact (hz j).sub (hz' j)
  have e := (sea_exact_moment s μ links hl hr (l j) hp a (hb j)).2
  have u := (sea_history_size_integral s μ links hl hp hr _ a (hb j)).2
  have h := residual_mass_pos s hr
  have b := mul_le_mul_of_nonneg_left (pair j) (show 0 ≤ (1+s.mass)/s.mass by positivity)
  have q : rowDifference s links d z z' j =
      strength s links (fun ω => (l j ω).row) := by
    funext ω
    rw [rowDifference,eq]
    rfl
  simp_rw [q,e]
  exact (add_le_add u b).trans (major j)

include hl hz hz' hk hc hw cover hp hr ha hW bound hm weight eq hb pair major in
theorem sea_from_original_pairs :
    Integrable (flagError s links d z z' k cell w t) ν ∧
      (∫ ω, flagError s links d z z' k cell w t ω ∂ν) ≤ rowFactor s d W A * ∑ j, M j :=
  sea_measured_rows s μ links hl d z z' hz hz' k hk cell hc w hw t cover hp hr ha hW bound M hm
    weight (sea_position_moment s μ links hl d z z' hz hz' hp hr M l eq F P hb pair major)

#print axioms XuGap.sea_differences_integrable
#print axioms XuGap.sea_measured_rows
#print axioms XuGap.sea_position_moment
#print axioms XuGap.sea_from_original_pairs
end XuGap
