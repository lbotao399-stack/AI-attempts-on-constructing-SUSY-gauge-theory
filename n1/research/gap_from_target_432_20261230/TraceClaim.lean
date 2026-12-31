import OneClaim

/-!
# The 24 current inputs, the 28 other inputs and one witness
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

open GoT GoT.Theory LocalStress

namespace TraceBalance

variable {T : Theory}

structure Core (T : Theory) : Prop where
  der_dim : ∀ μ n, ∀ V ∈ T.dim n, T.der μ V ∈ T.dim (n + 2)
  δ_dim : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1)
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  φ_dim : T.φ ∈ T.dim 6 ∧ T.φb ∈ T.dim 6
  R_dim : ∀ μ, T.R μ ∈ T.dim 6
  chiral : ∀ α, T.δb α T.φ = 0 ∧ T.δ α T.φb = 0

end TraceBalance
