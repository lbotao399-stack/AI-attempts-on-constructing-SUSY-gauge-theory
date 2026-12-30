import LatticeDag.Split.Ring.Frame
import Recon.Stmt.FreeDefs

/-!
# The nodes of the leaf `FreeFacts freeM`

Only statements. The composition is `Recon/Compose/Free.lean`.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## Algebra -/

/-- The homotopy: a closed element of a graded piece is its projection to the cohomology plus a variation, with the primitive in the graded piece
where `hom` lands. -/
def Homotopy : Prop := ∀ S S' : Submodule ℂ Alg, (∀ x ∈ S, hom x ∈ S' ∧ Qb 0 (hom x) + hom (Qb 0 x) ∈ S) →
  ∀ x ∈ S, Qb 0 x = 0 → ∃ T ∈ S', x = red x + Qb 0 T

/-- `red` is a projection that annihilates variations and has closed values. -/
def RedQb : Prop := ∀ x, red (Qb 0 x) = 0 ∧ Qb 0 (red x) = 0 ∧ red (red x) = red x

/-- What the maps do with the dimension. A letter has weight at least `3`. -/
structure Grade : Prop where
  rot : ∀ g S, ∀ x ∈ Wd S, rotA g x ∈ Wd S
  red : ∀ S, ∀ x ∈ Wd S, red x ∈ Wd S
  Qb : ∀ α S, ∀ x ∈ Wd S, Qb α x ∈ Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k = j + 1}
  Q : ∀ α S, ∀ x ∈ Wd S, Q α x ∈ Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k = j + 1}
  hom : ∀ S, ∀ x ∈ Wd S, hom x ∈ Wd {k | 3 ≤ k ∧ k + 1 ∈ S}
  vf : ∀ p q S, ∀ x ∈ Wd S, Free.red x = x → vf p q x ∈ Wd {k | 3 ≤ k ∧ ∃ j ∈ S, k + 2 * (p + q) = j + 4}
  C0 : C0 ∈ Wd {9}
  chi : chi ∈ Wd {7}

/-- The maps commute with the gauge group. -/
structure Colour : Prop where
  rot : ∀ g, ∀ x ∈ Inv, rotA g x ∈ Inv
  red : ∀ x ∈ Inv, red x ∈ Inv
  Qb : ∀ α, ∀ x ∈ Inv, Qb α x ∈ Inv
  Q : ∀ α, ∀ x ∈ Inv, Q α x ∈ Inv
  hom : ∀ x ∈ Inv, hom x ∈ Inv
  vf : ∀ p q, ∀ x ∈ Inv, vf p q x ∈ Inv
  C0 : C0 ∈ Inv
  chi : chi ∈ Inv

/-- What the maps do with the weights of the rotations. -/
structure Weight : Prop where
  red_left : ∀ A x, red (rotA (A, 1) x) = rotA (A, 1) (red x)
  red_right : ∀ w x, red (rotA (1, Sl2.dg w) x) = rotA (1, Sl2.dg w) (red x)
  Qb : ∀ r x, RW r x → RW (r - 1) (Qb 0 x)
  hom : ∀ r x, RW r x → RW (r + 1) (hom x)
  par : ∀ x ∈ Wd Set.univ, par x = rotA (Sl2.dg (-1), 1) (rotA (1, Sl2.dg (-1)) x)

/-- An invariant polynomial is a part of small dimension and a rest in `Hi`. -/
def Split : Prop := ∀ N, ∀ x ∈ Pol, ∃ a ∈ Low N, x - a ∈ Hi N

/-- `Q̄⁰_- Q⁰_α + Q⁰_α Q̄⁰_- = ∂_{α-}`, and `Q⁰_α` is odd. -/
def QbQ : Prop := ∀ α x, Qb 0 (Q α x) = Dd α x - Q α (Qb 0 x) ∧ par (Q α x) = -Q α (par x)

/-- Scaling with `g = z₀z₁` is the infinitesimal left rotation. -/
def Euler : Prop := ∀ (j : ℤ) x, LW j x → vf 1 1 x = (-j : ℂ) • x

/-! ## The free product -/

/-- The free product of invariant polynomials is an invariant polynomial. -/
def OpeStable : Prop := ∀ n u, ∀ A ∈ Pol, ∀ V ∈ Pol, ope n u A V ∈ Pol

/-- The orders of the Taylor series above `n` give weights above `2n+4`. -/
def Taylor : Prop := ∀ N n, N ≤ n → ∀ u, ∀ A ∈ Wd Set.univ, ∀ V ∈ Wd Set.univ, ope n u A V - ope N u A V ∈ Hi (2 * N + 4)

/-- **Ward identity** of `Q̄⁰_-` for the free product, exact at each order of the Taylor series. -/
def Ward : Prop := ∀ n u A V, Qb 0 (ope n u A V) = ope n u (Qb 0 A) V + ope n u (par A) (Qb 0 V)

/-- The derivative of the propagator is the multiplication by `μ_α μ̄_-`. -/
def PropDer : Prop := ∀ α (f : Spin) u, u ≠ 0 → dy α (fun u => prop u f) u = prop u (μ α * μb 0 * f)

/-- The coefficients of the free product are smooth away from `0`. -/
def Shape : Prop := ∀ (ℓ : Alg →ₗ[ℂ] ℂ) n A V, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ℓ (ope n u A V)) {0}ᶜ

/-- The derivative of the free product with respect to its first point, up to the order that the Taylor series misses. -/
def Slope : Prop := ∀ α n (ℓ : Alg →ₗ[ℂ] ℂ), (∀ x ∈ Hi (2 * n + 4), ℓ x = 0) → ∀ A ∈ Wd Set.univ, ∀ V ∈ Wd Set.univ, ∀ u, u ≠ 0 →
  dy α (fun u => ℓ (ope n u A V)) u = ℓ (ope n u (Dd α A) V)

/-! ## The integral -/

/-- The averaged cutoff is smooth, `1` near zero and `0` far away, and radial. -/
structure Cut : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) cut
  one : ∀ u, ‖u‖ ≤ 1 → cut u = 1
  zero : ∀ u, 4 ≤ ‖u‖ → cut u = 0
  radial : ∀ (R : E4 ≃ₗᵢ[ℝ] E4) u, cut (R u) = cut u

/-- The bracket is the integral of the shell, in each coordinate. -/
def Integral : Prop := ∀ g a b n (v : E a) (w : E b) (ℓ : E n →ₗ[ℂ] ℂ),
  Integrable (fun u => ℓ (shell g a b n u v w)) ∧ ℓ (bracket g a b n v w) = ∫ u, ℓ (shell g a b n u v w)

/-- Partial integration: `∂/∂y_α` annihilates `z` and the two derivatives commute. -/
def Parts : Prop := ∀ (g : MvPolynomial (Fin 2) ℂ) (H : E4 → ℂ), ContDiffOn ℝ (⊤ : ℕ∞) H {0}ᶜ →
  ∫ u, g.eval (z u) * (dcut 0 u * dy 1 H u - dcut 1 u * dy 0 H u) = 0

/-- The integrals over the shell. They vanish unless the exponents of `z` and `z̄` agree. -/
def Sphere : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a b i j : ℕ,
  ∫ u, z u 0 ^ a * z u 1 ^ b * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j) *
      (dcut 0 u * starRingEnd ℂ (z u 1) - dcut 1 u * starRingEnd ℂ (z u 0)) / ((‖u‖ : ℂ) ^ 2) ^ (i + j + 2) =
    if a = i ∧ b = j then κ * (i.factorial * j.factorial / (i + j + 1).factorial) else 0

/-- The propagator without `μ̄_-`. -/
def PropPlus : Prop := ∀ u (i j : ℕ), prop u (μ 0 ^ i * μ 1 ^ j * μb 1 ^ (i + j)) =
  (-1) ^ (i + j) * (i + j).factorial * (starRingEnd ℂ (z u 0) ^ i * starRingEnd ℂ (z u 1) ^ j) / ((‖u‖ : ℂ) ^ 2) ^ (i + j + 1)

/-- On the cohomology the free product with `Q_α C0` is a derivation: one contraction and one letter that remains. -/
def Contract : Prop := ∀ α n u x, red x = x → red (ope n u (Q α C0) x) = fl α n u x

/-- The shell around `C0` with `g = z₀^p z₁^q` acts as `vf p q` on the cohomology. The bound says that the Taylor series is long enough. -/
def Flow : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ ∀ p q b n : ℕ, b + 4 ≤ n + 2 * (p + q) → ∀ x ∈ Wd (Set.Iic b), red x = x → ∀ ℓ : Alg →ₗ[ℂ] ℂ,
  ∫ u, (z u 0 ^ p * z u 1 ^ q) * (dcut 0 u * ℓ (fl 1 n u x) - dcut 1 u * ℓ (fl 0 n u x)) = κ * ℓ (vf p q x)

/-! ## The table of small dimensions -/

/-- A letter without its colour, and the two contractions of the colour of at most three letters. -/
abbrev Ty : Type := Fin 4 × (Fin 2 → ℕ) × (Fin 2 → ℕ)
def Ty.nm (t : Ty) (c : Fin 3) : Name := (t.1, c, t.2)
def two (s t : Ty) : Alg := ∑ c, (s.nm c).letter * (t.nm c).letter
def three (s t r : Ty) : Alg := ∑ p : Equiv.Perm (Fin 3), (Equiv.Perm.sign p : ℂ) • ((s.nm (p 0)).letter * (t.nm (p 1)).letter * (r.nm (p 2)).letter)
/-- The invariant words of weight at most `N`. -/
def Contr (N : ℕ) : Set Alg :=
  {x | ∃ s t : Ty, (s.nm 0).Good ∧ (t.nm 0).Good ∧ (s.nm 0).wt + (t.nm 0).wt ≤ N ∧ x = two s t} ∪
  {x | ∃ s t r : Ty, (s.nm 0).Good ∧ (t.nm 0).Good ∧ (r.nm 0).Good ∧ (s.nm 0).wt + (t.nm 0).wt + (r.nm 0).wt ≤ N ∧ x = three s t r}

/-- Invariants with at most three letters are contractions with `δ` and `ε`, and one can fix the weights. -/
def Sorted : Prop := ∀ N, N ≤ 11 → ∀ r x, x ∈ Low N → RW r x →
  x ∈ Submodule.span ℂ {y ∈ Contr N | RW r y} ∧ ∀ l, LW l x → x ∈ Submodule.span ℂ {y ∈ Contr N | RW r y ∧ LW l y}

/-- The type `(0,1)` occurs at most once up to dimension four. -/
def One : Prop := ∃ x₀, ∀ x ∈ Low 8, LInv x → RW 2 x → (∀ t, rotA (1, Sl2.up t) x = x) → ∃ c : ℂ, x = c • x₀

/-- `tr λ̄₊F̄₊₊`: the only field of its dimension and dotted weight, and `Q̄⁰_+` does not annihilate it. -/
structure Chi : Prop where
  ne : chi ≠ 0
  left : LInv chi
  right : RW 3 chi
  high : ∀ t, rotA (1, Sl2.up t) chi = chi
  live : Qb 1 chi ≠ 0
  only : ∀ x ∈ Low 7, RW 3 x → ∃ c : ℂ, x = c • chi

/-- No field for `low`: neither in the cohomology nor as a primitive. -/
def Low8 : Prop := (∀ x ∈ Low 8, RW 3 x → red x = x → x = 0) ∧ ∀ x ∈ Low 7, RW 4 x → x = 0

/-- In dimension `9/2` the cohomology has only `C0`, and there are no variations of this weight. -/
def Curl9 : Prop := (∀ x ∈ Low 9, LInv x → RW 3 x → red x = x → ∃ c : ℂ, x = c • C0) ∧ ∀ x ∈ Low 8, RW 4 x → Qb 0 x = 0

end Recon.Free
