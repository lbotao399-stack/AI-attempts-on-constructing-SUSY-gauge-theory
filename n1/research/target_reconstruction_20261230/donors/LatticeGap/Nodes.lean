import LatticeGap.Sectors

/-!
# The nodes

Two kinds of open statements.

* **Closed statements** speak about every theory with certain properties. They contain no lattice.
* **Statements about the construction** speak about one `Programme`: one family of lattices, one
  choice of renormalized fields and, for each subsequence along which all correlation functions
  converge, one limit theory. All nodes speak about the same objects.

`Root.lean` proves `Existence` and `Final` from them. `Uxx` is upstream's number in
`n1/research/mass_gap_h1_u1_progress_20261228/rubric.json`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory

namespace LatticeGap

/-! ## Shared data -/

/-- A family of sectors with weights. -/
structure Decomposition (T : Theory) where
  Λ : Type
  [meas : MeasurableSpace Λ]
  μ : Measure Λ
  prob : IsProbabilityMeasure μ
  F : Λ → Sector T

attribute [instance] Decomposition.meas

/-- `⟨Ω, φ_{V₁}(h₁) ⋯ φ_{Vₙ}(hₙ) Ω⟩`. -/
def vev (T : Theory) (l : List (T.L × Test)) : ℂ :=
  ⟪(T.Ω : T.H), ((l.map fun p => T.field p.1 p.2).prod T.Ω : T.H)⟫_ℂ

end LatticeGap
