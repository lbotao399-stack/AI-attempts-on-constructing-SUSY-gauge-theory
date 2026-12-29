import GoT.Compat
import GoT.Defs

/-!
# Shared terms for the intermediate statements

Definitions only.
MG = `n1/research/mass_gap_20261227`: Descent, Uniform separation, Sector.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix

namespace GoT

namespace PoincareRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

theorem smear_integrable (f : Test) (v : H) :
    MeasureTheory.Integrable (fun x => f x • U.trans x v) :=
  ((f.integrable (μ := MeasureTheory.volume)).norm.mul_const ‖v‖).mono'
    (f.continuous.smul (U.trans_continuous v)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [norm_smul])

/-- Vectors of energy at most `E`, the range of the spectral projection `1_{[0,E]}(H)`: each
function of `(H, P)` whose symbol is supported in `p⁰ > E` kills them. -/
def low (E : ℝ) : Submodule ℂ H where
  carrier := {v | ∀ f : Test, Disjoint (tsupport (symbol f)) {p | p 0 ≤ E} →
    ∫ x, f x • U.trans x v = 0}
  zero_mem' := fun f _ => by simp
  add_mem' {v w} hv hw f hf := by
    simp only [map_add, smul_add]
    rw [MeasureTheory.integral_add (U.smear_integrable f v) (U.smear_integrable f w),
      hv f hf, hw f hf, add_zero]
  smul_mem' c v hv f hf := by
    simp only [map_smul, smul_comm _ c]
    rw [MeasureTheory.integral_smul, hv f hf, smul_zero]

/-- Translation as a map of smooth vectors. -/
def move (x : E4) (v : U.smooth) : U.smooth := ⟨U.trans x v, trans_mem v.2 x⟩

end PoincareRep

/-- The symbol is one on all transfers between vectors of energy at most one. Between such vectors
`field V h` is the point field `φ_V(0)`. -/
def Plateau (h : Test) : Prop := ∀ p : E4, ‖p‖ ≤ 4 → PoincareRep.symbol h p = 1

/-- Evaluation of a polynomial at the entries of two matrices, as in `SYM.rot_poly`. -/
def entries (A B : SL2) (i : Bool × Fin 2 × Fin 2) : ℂ :=
  if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

namespace Theory

variable (T : Theory)

/-- The descendant one-form `a_{ββ̇} = -3/(2 r̄ a ε_{-+}) Q̄_+ R_{ββ̇}`. [MG Descent (2)] -/
def aform (β β' : Fin 2) : T.L :=
  (-(3 / (2 * T.rb * T.a * epsd 0 1))) • T.δb 1 (T.bi T.R β β')

/-- `Θ_{αα̇,ββ̇}`. -/
def biΘ (α α' β β' : Fin 2) : T.L := ∑ μ, ∑ ν, (tm μ α α' * tm ν β β') • T.Θ μ ν

/-- The curl of opposite chirality, from the supercurrent `J`. [MG Sector §1] -/
def curlOpp : T.L :=
  T.dd 1 0 (T.bi (fun μ => T.J μ 1) 1 1) - T.dd 1 1 (T.bi (fun μ => T.J μ 1) 1 0)

/-- All derivatives of the field vanish. The label of a multiple of the identity is of this kind. -/
def Static (V : T.L) : Prop := ∀ μ, T.der μ V = 0

/-- The compressions of the curl to low energy are `o(E^{9/2})`. [MG Uniform separation (1)] -/
def CurlSmall : Prop :=
  ∀ h : Test, Plateau h → ∀ ε > 0, ∃ E₀ > 0, ∀ E, 0 < E → E ≤ E₀ → ∀ v w : T.U.smooth,
    (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
      ‖⟪(w : T.H), (T.field T.curl h v : T.H)⟫_ℂ‖ ≤
        ε * E ^ (9 / 2 : ℝ) * ‖(v : T.H)‖ * ‖(w : T.H)‖

/-- The body of `RingRelation` for a given constant `ξ`. -/
def RingAt (S : T.ShortDistance 6 6) (ξ : ℂ) : Prop :=
  ∃ (Y E : ℝ → T.L) (δ : ℝ) (K : ℕ), 0 < δ ∧
    (∀ s, Y s ∈ T.dim 11 ∧ T.LeftScalar 1 (Y s)) ∧
    (∀ s, 0 < s → S.D (pair s) (-pair s) T.φ T.φ - T.δb 0 (Y s) - E s ∈ T.nonscalar) ∧
    (∀ s, 0 < s → ∀ g, T.rot g (T.δb 0 (Y s) + E s) = T.δb 0 (Y s) + E s) ∧
    (∃ C, ∀ s, 0 < s → s ≤ 1 → ‖S.c (pair s) (-pair s) T.φ T.φ - ξ‖ ≤ C * s ^ δ) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ s, 0 < s → s ≤ 1 →
      ‖ℓ (E s)‖ ≤ C * s ^ δ ∧ ‖ℓ (Y s)‖ ≤ C / s ^ K

theorem ringRelation_iff (S : T.ShortDistance 6 6) : T.RingRelation S ↔ ∃ ξ, T.RingAt S ξ :=
  Iff.rfl

/-- A family of labels indexed by pairs of points tends to zero with a power, at time zero, in each
coordinate that does not see multiples of the identity. -/
def Negligible (Z : E4 → E4 → T.L) : Prop :=
  ∀ κ, ∀ ℓ : T.L →ₗ[ℂ] ℂ, (∀ V, T.Static V → ℓ V = 0) →
    ∃ (C δ r : ℝ), 0 < δ ∧ 0 < r ∧ ∀ x y, (x, y) ∈ Shape κ r → x 0 = 0 → y 0 = 0 →
      ‖ℓ (Z x y)‖ ≤ C * dist x y ^ δ

end Theory

end GoT
