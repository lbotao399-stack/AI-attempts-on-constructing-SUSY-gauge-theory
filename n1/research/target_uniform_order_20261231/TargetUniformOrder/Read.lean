import TargetUniformOrder.Chart
import TargetUniformOrder.Symbol
import TargetUniformOrder.Lattice

/-! Exact finite-volume oscillatory reading. Only frequencies and lattice samples enter the window. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

abbrev Sites (k : ℕ) := Fin k → Space
abbrev Frequency (k : ℕ) := ChartSpace (Sites k)

def response (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (m n : ℕ) (b : Sites k → ℂ) (ξ : Frequency k) : ℂ :=
  latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l
    (fun y => b y * wave ((chart (Sites k)).symm y) ξ)

def site (N : ℕ+) (a : ℝ) (x : Fin k → Lattice N) : Sites k :=
  fun i => position a (x i)

def amplitude (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) : ℂ :=
  (a:ℂ)^(4*k) * expectation β c
    (fun U => (List.ofFn fun i => ∑ j, Z (l i) j • latticeField (x i) U j).prod)

theorem response_eq (m n : ℕ) (b : Sites k → ℂ) :
    response c N a β Z l m n b =
      symbol (chart (Sites k)) (site (N m n) (a m n))
        (amplitude (N m n) (a m n) (β m n) c (Z m n) l) b := by
  funext ξ
  unfold response latticeCorrelation symbol amplitude site
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem response_continuous (m n : ℕ) (b : Sites k → ℂ) :
    Continuous (response c N a β Z l m n b) := by
  rw [response_eq]
  exact symbol_continuous _ _ _ _

theorem lattice_read (m n : ℕ) {b : Sites k → ℂ} (hb : ∀ y ∈ K, b y = 1)
    (f : TestSpace (Sites k)) (hf : f ∈ testsOn K) :
    latticeForm c N a β Z l m n f = ∫ ξ : Frequency k,
      response c N a β Z l m n b ξ * transformed (chart (Sites k)) f ξ := by
  rw [response_eq,← read_symbol _ _ _ hb f hf]
  change latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f = _
  unfold latticeCorrelation amplitude site
  apply Finset.sum_congr rfl
  intro x _
  ring

end
end TargetReconstruction.UniformOrder
