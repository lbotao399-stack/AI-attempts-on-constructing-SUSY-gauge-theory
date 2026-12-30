import LatticeGap.Xi.Nodes
import LatticeDag.Charges
import Recon.Stmt.Fibres

/-!
# The nodes of the leaf `ChargesFromLabels`

On combinations of words the charge is the variation `vary`, a formula. It is well defined on vectors because of a bound, and the bound comes from the algebra.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Sectors

namespace Recon.Charge

/-- The premises of the leaf. -/
structure Vars (T : Theory) : Prop where
  fields : Fields T
  rel : Relativity T
  inj : FieldInjective T
  odd : ∀ α V, T.par (T.δ α V) = -T.δ α (T.par V) ∧ T.par (T.δb α V) = -T.δb α (T.par V)
  mixed : ∀ α α' V, T.δ α (T.δb α' V) + T.δb α' (T.δ α V) = (T.a : ℂ) • T.dd α α' V
  star : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V))
  total : ∀ α (l : Word T.L), (∀ p ∈ l, HasCompactSupport p.2) → varied (T.δ α) (vev T) [] l = 0 ∧ varied (T.δb α) (vev T) [] l = 0

variable {T : Theory}

/-- The variation of a word: one label is varied, the parity acts on the labels before it. -/
def varyWord (d : Module.End ℂ T.L) : List (T.L × Test) → Combo T
  | [] => 0
  | p :: l => Finsupp.single ((d p.1, p.2) :: l) 1 + op (T.par p.1) p.2 (varyWord d l)

/-- The variation of a combination of words. -/
def vary (d : Module.End ℂ T.L) : Combo T →ₗ[ℂ] Combo T := Finsupp.linearCombination ℂ (varyWord d)

/-- N1. The adjoint of labels is an involution and commutes with the parity. By `field_star`, `field_lor` at `-1` and injectivity. -/
def StarLaws : Prop := ∀ T : Theory, Fields T → Relativity T → FieldInjective T →
  (∀ V, T.star (T.star V) = V) ∧ ∀ V, T.star (T.par V) = T.par (T.star V)

/-- N2. The two variations are minus adjoint to each other. By the total variation of `Yᵒᵖ* ++ X`. -/
def VaryAdjoint : Prop := ∀ T : Theory, Vars T → ∀ α, ∀ X ∈ cpt T, ∀ Y ∈ cpt T,
  ⟪(vec (whole T) Y : T.H), (vec (whole T) (vary (T.δb α) X) : T.H)⟫_ℂ = -⟪(vec (whole T) (vary (T.δ α) Y) : T.H), (vec (whole T) X : T.H)⟫_ℂ

/-- N3. The anticommutator is a combination of the momenta. The cross terms cancel by `odd`; `field_der` and the momentum of a word give the rest. -/
def VaryAlgebra : Prop := ∀ T : Theory, Vars T → ∀ α α', ∃ c : Fin 4 → ℂ, ∀ X : Combo T,
  vec (whole T) (vary (T.δ α) (vary (T.δb α') X) + vary (T.δb α') (vary (T.δ α) X)) = ∑ μ, c μ • T.U.P μ (vec (whole T) X)

/-- N4. The variation commutes with the momentum, already on combinations of words. No premise. -/
def VaryMom : Prop := ∀ (T : Theory) (d : Module.End ℂ T.L) (μ : Fin 4) (X : Combo T), vary d (mom μ X) = mom μ (vary d X)

/-- N5. The momentum of a word is the word of `mom`. -/
def VecMom : Prop := ∀ T : Theory, Fields T → ∀ (μ : Fin 4) (X : Combo T), vec (whole T) (mom μ X) = T.U.P μ (vec (whole T) X)

/-- N6. The variation is bounded by one power of the energy. By `‖q X‖² + ‖q̄ X‖² = -⟪X, {q, q̄} X⟫`. -/
def VaryBound : Prop := ∀ T : Theory, Vars T → ∀ α, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ X ∈ cpt T,
  ‖(T.U.energy k (vec (whole T) (vary (T.δ α) X)) : T.H)‖ ≤ C * ‖(T.U.energy (k + 1) (vec (whole T) X) : T.H)‖ ∧
  ‖(T.U.energy k (vec (whole T) (vary (T.δb α) X)) : T.H)‖ ≤ C * ‖(T.U.energy (k + 1) (vec (whole T) X) : T.H)‖

/-- `Q` is the variation `d` on local vectors, with the energy bound everywhere. -/
def Implements (T : Theory) (d : Module.End ℂ T.L) (Q : Module.End ℂ T.U.smooth) : Prop :=
  (∀ X ∈ cpt T, Q (vec (whole T) X) = vec (whole T) (vary d X)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k v, ‖(T.U.energy k (Q v) : T.H)‖ ≤ C * ‖(T.U.energy (k + 1) v : T.H)‖

/-- N7. A bounded variation is an operator on all smooth vectors. By `Recon.CoreExtend` on `localVectors`. -/
def ExtendVary : Prop := ∀ T : Theory, Fields T → Relativity T → ∀ (d : Module.End ℂ T.L) (C : ℝ), 0 ≤ C →
  (∀ k, ∀ X ∈ cpt T, ‖(T.U.energy k (vec (whole T) (vary d X)) : T.H)‖ ≤ C * ‖(T.U.energy (k + 1) (vec (whole T) X) : T.H)‖) →
  ∃ Q, Implements T d Q

/-- N8. The rule with one field, for all tests and all smooth vectors. True for words by the formula; then density of words and of compact tests. -/
def VaryRule : Prop := ∀ T : Theory, Fields T → ∀ (d : Module.End ℂ T.L) (Q : Module.End ℂ T.U.smooth), Implements T d Q →
  Q T.Ω = 0 ∧ ∀ V (h : Test), Q * T.field V h - T.field (T.par V) h * Q = T.field (d V) h

/-- N9. The adjoint passes from local vectors to all smooth vectors. -/
def AdjointAll : Prop := ∀ T : Theory, Fields T → ∀ d d' Q Q', Implements T d Q → Implements T d' Q' →
  (∀ X ∈ cpt T, ∀ Y ∈ cpt T, ⟪(vec (whole T) Y : T.H), (vec (whole T) (vary d' X) : T.H)⟫_ℂ = -⟪(vec (whole T) (vary d Y) : T.H), (vec (whole T) X : T.H)⟫_ℂ) →
  ∀ v w : T.U.smooth, ⟪(w : T.H), (Q' v : T.H)⟫_ℂ = -⟪(Q w : T.H), (v : T.H)⟫_ℂ

end Recon.Charge
