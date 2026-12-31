import TargetReconstruction.Energy.Slope.Hypotheses
import Recon.Proof.Montel
import Recon.Proof.LimitMoment

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Compact.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The compactness argument of Recon.Family.raw_of, on any given
sequence of cutoffs. All lattices and shifted cutoff labels share one
extraction. Only the two disk bounds and the coupling estimate enter. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

theorem extract (g : Facts X) (s : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∃ D P d, Raw X (s ∘ c) D P d := by
  obtain ⟨M, hM⟩ := g.size
  obtain ⟨C, hC⟩ := g.coupling
  let e : ℕ ≃ ℕ × ℕ × Fin 3 := (@Denumerable.eqv _ (Classical.choice (nonempty_denumerable (ℕ × ℕ × Fin 3)))).symm
  let G : ℕ × ℕ × Fin 3 → ℕ → ℂ → ℂ := fun a N =>
    ![X.F a.1 (s N + a.2.1 * X.K), X.FP a.1 (s N + a.2.1 * X.K), deriv (X.b a.1 (s N + a.2.1 * X.K))] a.2.2
  let B : ℕ × ℕ × Fin 3 → ℝ := fun a => ![Real.exp (M * X.V a.1), Real.exp (M * X.V a.1), C] a.2.2
  have bd : ∀ a N, DifferentiableOn ℂ (G a N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖G a N z‖ ≤ B a := by
    rintro ⟨i, l, t⟩ N
    obtain ⟨f1, f2, f3⟩ := hM i (s N + l * X.K)
    obtain ⟨b1, b2⟩ := hC i (s N + l * X.K)
    fin_cases t
    · exact ⟨f1, fun z hz => (f3 z hz).1⟩
    · exact ⟨f2, fun z hz => (f3 z hz).2⟩
    · exact ⟨b1.deriv Metric.isOpen_ball, b2⟩
  obtain ⟨c, hc, h, hh⟩ := montel X.R (fun a => G (e a)) (fun a => B (e a)) g.R fun a N => bd (e a) N
  have k (i l : ℕ) (t : Fin 3) := hh (e.symm (i, l, t))
  simp only [e.apply_symm_apply] at k
  exact ⟨c, hc, fun i l => h (e.symm (i, l, 0)), fun i l => h (e.symm (i, l, 1)), fun i l => h (e.symm (i, l, 2)),
    fun i l => ⟨(k i l 0).1, (k i l 1).1, (k i l 2).1⟩, fun i l => (k i l 0).2, fun i l => (k i l 1).2, fun i l => (k i l 2).2⟩

end SlopeSelection
