import ChargeLimit.ScreenJetAlgebra

/-! Testing a matrix jet against individual entries. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {H : ℝ → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {t : ℝ}

lemma entries (h : Jet H A B C) (i j : I) :
    Jet (fun s => H s i j) (A i j) (B i j) (C i j) :=
  h.map (entryLinearMap ℝ ℂ i j).toContinuousLinearMap

lemma of_entries (h : ∀ i j,
    Jet (fun s => H s i j) (A i j) (B i j) (C i j)) : Jet H A B C := by
  have hs : ContDiffAt ℝ 2 H 0 := by
    have he : ContDiffAt ℝ 2 (fun s => fun i j => H s i j) 0 :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (h i j).smooth
    exact (Thermal.Vacuum.assemble I).toContinuousLinearMap.contDiff.contDiffAt.comp 0 he
  have hh (i j : I) := (h i j).unique (entries (jet hs) i j)
  rw [Matrix.ext fun i j => (hh i j).1, Matrix.ext fun i j => (hh i j).2.1,
    Matrix.ext fun i j => (hh i j).2.2]
  exact jet hs

end ChargeLimit.Screening
