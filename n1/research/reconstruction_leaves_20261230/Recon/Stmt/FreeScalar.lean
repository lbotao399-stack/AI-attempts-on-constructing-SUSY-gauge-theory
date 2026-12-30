import Recon.Stmt.Free
import Recon.Stmt.FreeStep

/-!
# The free nodes of the leaf `ScalarStep freeM`

Only statements. Convention: `LW` counts `μ₁` minus `μ₀`, `RW` counts `μ̄₊` minus `μ̄₋`.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-! ## The fields of the table -/

/-- `S = tr λλ`, and `K = det λ₁`. -/
def sS : Alg := ∑ c, lam c (μ 0) * lam c (μ 1)
def sK : Alg := lam 0 (μ 1) * lam 1 (μ 1) * lam 2 (μ 1)
/-- The fields of dimension five and weight `(-2, 2)` in the cohomology, lowest for the left rotations. -/
def sU : Alg := ∑ p : Equiv.Perm (Fin 3), (Equiv.Perm.sign p : ℂ) • (lam (p 0) (μ 0) * lam (p 1) (μ 0) * Fbar (p 2) (μb 1 ^ 2))
def sG : Alg := ∑ c, (lam c (μ 0) * lam c (μ 0 ^ 2 * μ 1 * μb 1 ^ 2) - lam c (μ 1) * lam c (μ 0 ^ 3 * μb 1 ^ 2))
def sP : Alg := ∑ c, lam c (μ 0 ^ 2 * μb 1) * lam c (μ 0 * μ 1 * μb 1)
/-- The field of dimension four and weight `(3, 1)` for `h = 1`, `(-3, 1)` for `h = 0`. -/
def sZ (h : Fin 2) : Alg := ∑ c, lam c (μ h) * lam c (μ h ^ 2 * μb 1)
/-- The two fields of dimension `9/2` and weight `(-2, 3)`. -/
def sA : Alg := ∑ c, lam c (μ 0) * Fbar c (μ 0 * μb 1 ^ 3)
def sB : Alg := ∑ c, lam c (μ 0 ^ 2 * μb 1) * Fbar c (μb 1 ^ 2)

/-! ## Nodes -/

/-- The rotations are an action. -/
def RotMul : Prop := ∀ g h x, rotA (g * h) x = rotA g (rotA h x)

/-- The homotopy and `Q̄⁰_-` commute with the left rotations. -/
def LeftHom : Prop := ∀ (A : SL) x, hom (rotA (A, 1) x) = rotA (A, 1) (hom x) ∧ Qb 0 (rotA (A, 1) x) = rotA (A, 1) (Qb 0 x)

/-- An invariant has at least two letters, and a letter of weight `w` has at most `w - 2` spinors. -/
def Count : Prop := ∀ N l r, ∀ x ∈ Low N, LW l x → RW r x → (N : ℤ) < |l| + |r| + 4 → x = 0

/-- The spaces, weights and closedness of the special fields. -/
structure Special : Prop where
  S : sS ∈ Low 6
  S2 : sS * sS ∈ Low 12
  K : sK ∈ Low 9 ∧ red sK = sK ∧ par sK = -sK
  U : sU ∈ Low 10 ∧ red sU = sU
  G : sG ∈ Low 10 ∧ red sG = sG
  P : sP ∈ Low 10 ∧ red sP = sP
  Z : ∀ h, sZ h ∈ Low 8 ∧ RW 1 (sZ h) ∧ LW (![-3, 3] h) (sZ h)
  A : sA ∈ Low 9 ∧ LW (-2) sA ∧ RW 3 sA
  B : sB ∈ Low 9 ∧ LW (-2) sB ∧ RW 3 sB
  flow : vf 1 2 sG = (4 : ℂ) • sZ 0

/-- `Z ≠ 0`, and the fields `A`, `B` are independent. -/
def Indep : Prop := (∀ h, sZ h ≠ 0) ∧ ∀ x y : ℂ, x • sA + y • sB = 0 → x = 0 ∧ y = 0

/-- The cohomology with at most three letters, in the weights that occur. -/
structure RedTab : Prop where
  five : ∀ x ∈ Low 5, x = 0
  six : ∀ x ∈ Low 6, LInv x → RW 0 x → red x = x → ∃ a : ℂ, x = a • sS
  eight : ∀ x ∈ Low 8, LW 3 x → RW 0 x → red x = x → x = 0
  nine : ∀ x ∈ Low 9, LW 3 x → RW 0 x → red x = x → ∃ a : ℂ, x = a • sK
  ten : ∀ x ∈ Low 10, LW (-2) x → RW 2 x → red x = x → (∀ s, rotA (Sl2.lo s, 1) x = x) → ∃ a b c : ℂ, x = a • sU + b • sG + c • sP

/-- The fields of two extreme weights are closed. -/
def Live : Prop := (∀ x ∈ Low 9, LW (-2) x → RW 3 x → Qb 0 x = 0) ∧ ∀ x ∈ Low 8, LW 3 x → RW 1 x → Qb 0 x = 0

/-- The scalars without `μ̄` up to dimension six are `S` and `S²`. -/
def Twelve : Prop := ∀ x ∈ Low 12, LInv x → RW 0 x → red x = x → ∃ a b : ℂ, x = a • sS + b • (sS * sS)

/-- The free product with `Q_α K` on the cohomology: one contraction, two letters `λ` remain. -/
def ContractK : Prop := ∀ α n u x, red x = x → red (ope n u (Q α sK) x) =
  -∑ c : Fin 3, lam (c + 1) (t0 n u * μ 1) * lam (c + 2) (t0 n u * μ 1) * annE (ct u (μ α * μ 1) ∘ₗ .snd ℂ _ _ ∘ₗ .proj c) x

/-- The shell around `K` with `g = z₁`: `U` gives a multiple of `S²`, and `G`, `P` give nothing. -/
def FlowK : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (e : E 9) (v : E 10) (x y z : ℂ), inc 9 e = sK → inc 10 v = x • sU + y • sG + z • sP →
  red (inc 12 (bracket (.X 1) 9 10 12 e v)) = (κ * x) • (sS * sS)

end Recon.Free
