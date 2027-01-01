import ChargeLimit.MIDRead
import ChargeLimit.MIDBound

/-! A uniform removable singularity and the measured logarithm at nonzero amplitude. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}

def experiment (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  paired i j N (fun A => readout β c A t)

lemma regular (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) :
    experiment β c i j N 0 = matter β c i j N := by
  simp only [experiment,read_zero,matter]

theorem measured_error (hc : IsCutoff c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {β : ℝ}, 0 < β → ∀ {N : ℕ+}, 4 ≤ N.val →
      ∀ (i j : Fin 4) (t : ℝ), |t| * (N.val:ℝ)^2 < δ →
      |experiment β c i j N t - matter β c i j N| ≤ K * (|t| * (N.val:ℝ)^3)^2 := by
  obtain ⟨δ,K,hd,hK,h⟩ := error hc
  refine ⟨δ,2*K,hd,by positivity,?_⟩
  intro β hb N n i j t ht
  rw [mul_assoc]
  apply paired_bound n (by positivity)
  intro s
  have ha := (mul_le_mul_of_nonneg_left (size i j s N) (abs_nonneg t)).trans_lt ht
  exact (h hb i (shape (opposite N) j s) t ha).2.2.trans (mass_fourth i j s N t hK.le)

theorem measured_log (hc : IsCutoff c) (e : i ≠ j) :
    ∃ δ C K : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧ ∀ {β : ℝ}, 0 < β → ∀ {N : ℕ+}, 4 ≤ N.val →
      ∀ {t : ℝ}, |t| * (N.val:ℝ)^2 < δ →
      |experiment β c i j N t - 2/(3*Real.pi^2) * Real.log N.val| ≤
        C + K * (|t| * (N.val:ℝ)^3)^2 := by
  obtain ⟨δ,K,hd,hK,h⟩ := measured_error hc
  obtain ⟨C,hC,hv⟩ := logarithm e
  refine ⟨δ,C,K,hd,hC,hK,?_⟩
  intro β hb N n t ht
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (h hb n i j t ht) (hv n hc hb))

end ChargeLimit.HardStep
