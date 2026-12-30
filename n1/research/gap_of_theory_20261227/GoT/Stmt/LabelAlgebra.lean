import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- The supersymmetry algebra on labels: parity, derivatives, and
`{Q_α, Q̄_β̇} = a ∂_{αβ̇}`. [used throughout MG Descent §1] -/
def Stmt.LabelAlgebra : Prop := ∀ T : Theory, Core T →
  (∀ V, T.par (T.par V) = V) ∧
  (∀ α V, T.par (T.δ α V) = -T.δ α (T.par V) ∧ T.par (T.δb α V) = -T.δb α (T.par V)) ∧
  (∀ μ V, T.par (T.der μ V) = T.der μ (T.par V)) ∧
  (∀ α β V, T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0) ∧
  (∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0) ∧
  (∀ α β V, T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V) ∧
  (∀ α μ V, T.δ α (T.der μ V) = T.der μ (T.δ α V) ∧
    T.δb α (T.der μ V) = T.der μ (T.δb α V)) ∧
  ∀ μ ν V, T.der μ (T.der ν V) = T.der ν (T.der μ V)

end GoT
