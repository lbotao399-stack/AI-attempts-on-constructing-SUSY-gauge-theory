import LatticeDag.Split.Ring.Rotation

/-!
# The finite facts for the leaf `SquareNotClosed`

Only the statement. The composition is `Recon/Compose/Square.lean`. `OA` is `n1/research/overlap_adjoint_20261205`; dimensions are counted in halves.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit

namespace Recon

/-- `v` has the weights of a lower index `1` (dotted `+`) of both kinds. -/
def One1 (M : Free) (N : ℕ) (v : M.X N) : Prop :=
  (∀ z : ℂˣ, M.rot N (Sl2.dg z, 1) v = (z : ℂ) • v) ∧ ∀ z : ℂˣ, M.rot N (1, Sl2.dg z) v = (z : ℂ) • v

/-- Finite facts about the free polynomials, for `v⁰_g(p S⁰, tr F̄₊₊²)`, `S⁰ = tr λ^α λ_α`.
`live`: `Q̄⁰_+` annihilates no right scalar of left weight `1/2` up to dimension `7/2` (they are the components of `tr F_{αβ}λ_γ`).
`low`: no closed field of weights `(1/2, 1/2)` up to dimension `7/2` (the only field is `tr λ_1 λ̄₊`).
`three`: no field of right weight `3/2` up to dimension three.
`shell`: up to dimension four the closed left-highest fields of weights `(1/2, 1/2)` are the multiples of `p_1 S⁰`, the left scalars of right weight two those of
`tr F̄₊₊²`. For `g = z₀z₁` the bracket is a multiple of `tr λ_1 F̄₊₊`, not zero, and has right weight one. -/
structure AnomalyFacts (M : Free) : Prop where
  live : ∀ v : M.X 7, (∀ B, M.rot 7 (1, B) v = v) → (∀ z : ℂˣ, M.rot 7 (Sl2.dg z, 1) v = (z : ℂ) • v) → M.δb 7 1 v = 0 → v = 0
  low : ∀ v : M.X 7, One1 M 7 v → M.δb 7 0 v = 0 → v = 0
  three : ∀ v : M.X 6, (∀ z : ℂˣ, M.rot 6 (1, Sl2.dg z) v = (z : ℂ) ^ 3 • v) → v = 0
  shell : ∀ v : M.X 8, v ≠ 0 → One1 M 8 v → (∀ t, M.rot 8 (Sl2.up t, 1) v = v) → M.δb 8 0 v = 0 → ∀ w : M.X 8, w ≠ 0 → M.LS 8 4 w →
    ∃ g : MvPolynomial (Fin 2) ℂ, g.IsHomogeneous 2 ∧ M.br g 8 8 7 v w ≠ 0 ∧ ∀ z : ℂˣ, M.rot 7 (1, Sl2.dg z) (M.br g 8 8 7 v w) = (z : ℂ) ^ 2 • M.br g 8 8 7 v w

end Recon
