import TargetReconstruction.Energy.Real.Data
import TargetReconstruction.Energy.Slope.Compact

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Pair.lean` (#2558, Guo Shaoyang).

 Extract the two partition functions at every period and translated cutoff, with no derivative of the bare coupling. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

structure PairLimit (X : Model) (c : ℕ → ℕ) (D P : ℕ → ℕ → ℂ → ℂ) : Prop where
  holo : ∀ i l, DifferentiableOn ℂ (D i l) (Metric.ball 0 X.R) ∧
    DifferentiableOn ℂ (P i l) (Metric.ball 0 X.R)
  F : ∀ i l, TendstoLocallyUniformlyOn (fun j => X.F i (c j + l * X.K)) (D i l) atTop (Metric.ball 0 X.R)
  FP : ∀ i l, TendstoLocallyUniformlyOn (fun j => X.FP i (c j + l * X.K)) (P i l) atTop (Metric.ball 0 X.R)

theorem real_extract (g : RealData X) (s : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∃ D P, PairLimit X (s ∘ c) D P := by
  obtain ⟨M, hM⟩ := g.size
  let e : ℕ ≃ ℕ × ℕ × Fin 2 := (@Denumerable.eqv _ (Classical.choice (nonempty_denumerable (ℕ × ℕ × Fin 2)))).symm
  let G : ℕ × ℕ × Fin 2 → ℕ → ℂ → ℂ := fun a N =>
    ![X.F a.1 (s N + a.2.1 * X.K), X.FP a.1 (s N + a.2.1 * X.K)] a.2.2
  let B : ℕ × ℕ × Fin 2 → ℝ := fun a => ![Real.exp (M * X.V a.1), Real.exp (M * X.V a.1)] a.2.2
  have bd : ∀ a N, DifferentiableOn ℂ (G a N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖G a N z‖ ≤ B a := by
    rintro ⟨i, l, t⟩ N
    obtain ⟨f1, f2, f3⟩ := hM i (s N + l * X.K)
    fin_cases t
    · exact ⟨f1, fun z hz => (f3 z hz).1⟩
    · exact ⟨f2, fun z hz => (f3 z hz).2⟩
  obtain ⟨c, hc, h, hh⟩ := montel X.R (fun a => G (e a)) (fun a => B (e a)) g.R fun a N => bd (e a) N
  have k (i l : ℕ) (t : Fin 2) := hh (e.symm (i, l, t))
  simp only [e.apply_symm_apply] at k
  exact ⟨c, hc, fun i l => h (e.symm (i, l, 0)), fun i l => h (e.symm (i, l, 1)),
    fun i l => ⟨(k i l 0).1, (k i l 1).1⟩, fun i l => (k i l 0).2, fun i l => (k i l 1).2⟩

end RealSlopes
