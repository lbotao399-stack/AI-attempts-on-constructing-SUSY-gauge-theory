import ChargeLimit.HaarEliminate
import ChargeLimit.ContactHierarchy

/-! Reproduction of the article's literal finite correlations from
the reduced Wilson weight, including coincident positions, the empty
word and arbitrary field mixing. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

open Contact ChargeLimit.Finite
variable {c : SU2 → ℝ}

def evaluated (β : ℝ) (c : SU2 → ℝ) (P : Retained N → Grassmann N) : ℂ :=
  reduced β c P / reduced (N:=N) β c (fun _ => 1)

lemma denominator (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) = reduced (N:=N) β c (fun _ => 1) :=
  numerator β c (O:=fun _ => 1) (fun _ _ _ => rfl) (words_integrable β hc 1 []).1

lemma reduced_ne (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    reduced (N:=N) β c (fun _ => 1) ≠ 0 := by
  rw [← denominator _ _ hc]
  exact denominator_ne _ hc

theorem evaluate (β : ℝ) (hc : IsCutoff c) {O : GaugeField (N*2) → Grassmann N}
    (ho : Exposed O) (hi : Integrable (weighted β c O) (gaugeMeasure (N*2))) :
    expectation β c O = evaluated β c (transform O) := by
  rw [expectation,numerator _ _ ho hi,denominator _ _ hc,evaluated]

theorem both_words (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ) (w : Sites N) :
    expectation β c (fun U => literal Z U w) =
      evaluated β c (transform (fun U => literal Z U w)) ∧
    expectation β c (fun U => complete Z U w) =
      evaluated β c (transform (fun U => complete Z U w)) :=
  ⟨evaluate β hc (fun _ _ h => literal_eq h Z w) (words_integrable β hc Z w).1,
    evaluate β hc (fun _ _ h => complete_eq h Z w) (words_integrable β hc Z w).2⟩

def table (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ)
    {k : ℕ} (l : Fin k → Paper.Field) (f : Ordered.Points k → ℂ) : ℂ :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
    evaluated β c (transform (fun U => literal Z U (sites l x)))

theorem table_eq (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    {k : ℕ} (l : Fin k → Paper.Field) (f : Ordered.Points k → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f = table N a β c Z l f := by
  refine Finset.sum_congr rfl fun x _ => ?_
  apply congrArg (fun b : ℂ => (a:ℂ)^(4*k) * f (fun j => position a (x j)) * b)
  exact (congrArg (expectation β c)
    (funext (sites_literal Z l x)).symm).trans (both_words β hc Z (sites l x)).1

end ChargeLimit.Haar
