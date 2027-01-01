import TargetReconstruction.Statements

/-!
# The algebra of the supercharges (Step 30 (b)): statements

The charges are given as in `Paper.Supersymmetry`, by matrix elements on the domain. One cannot multiply such limits directly. `ChargeDomain` says that
the charges are operators on the domain. Then `ChargeAlgebra` computes the anticommutators: in one factor the charge is replaced by the
integral of the current over a large ball, and the other charge acts on the current. This file has definitions only.

**`ChargeAlgebra` does not supply Step 30 (b).** `ChargeData.charge` and `ChargeData.flux_zero` ask for limits between all smooth vectors. The theory of the
notes does not satisfy this: the norm of `S⁰(h R) Ω` grows with `R`. Step 28 has the limits only between words applied to the vacuum. The root theorem (#2202)
takes another way, from the algebra of the variations of labels.

Both statements are for the full domain of smooth vectors (`Regular`), hence before `Restriction`. The conclusions are about matrix elements, so
they hold on each smaller domain too.
-/

namespace TargetReconstruction
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **Charges are operators on the domain.** An operator on the smooth vectors that has an adjoint there and commutes with the translations maps smooth
vectors to smooth vectors, and it is bounded by a power of the energy.

Hypotheses: `Regular` from Step 20; `Q`, its adjoint and the translations from Step 28. No algebra is used. -/
def ChargeDomain : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T →
    ∀ Q Qstar : T.domain →ₗ[ℂ] T.H, (∀ ψ χ : T.domain, ⟪Qstar ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q χ⟫_ℂ) →
    (∀ a (ψ χ : T.domain), T.poincare a 1 ψ = χ → T.poincare a 1 (Q ψ) = Q χ) →
    ∃ Q' : T.domain →ₗ[ℂ] T.domain, (∀ ψ, (Q' ψ : T.H) = Q ψ) ∧
      ∀ E : T.domain →ₗ[ℂ] T.domain, (∀ ψ, (E ψ : T.H) = ψ + T.momentum 3 ψ) →
        ∃ N : ℕ, ∀ n : ℕ, ∃ C : ℝ, ∀ ψ, ‖((E^n) (Q' ψ) : T.H)‖ ≤ C * ‖((E^(n+N)) ψ : T.H)‖

/-- Averages over balls whose radii grow, as in Step 23 (b): `h R` is an average of members of a charge sequence, and the weight of each single member
goes to zero. A charge sequence is such an average of itself, and the limits of Step 28 hold along such averages too. -/
def IsBallAverage (h : ℕ → Test) : Prop :=
  ∃ h₀, IsChargeSequence h₀ ∧ ∃ (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ), (∀ R r, 0 ≤ w R r) ∧ (∀ R, ∑ r ∈ Finset.range (m R), w R r = 1) ∧
    (∀ r, Tendsto (fun R => w R r) atTop (𝓝 0)) ∧ ∀ R, h R = ∑ r ∈ Finset.range (m R), (w R r : ℂ) • h₀ r

/-- What the earlier steps have to supply for the algebra. `J α` is the label of the time component `S⁰_α` of the supercurrent. In `Paper.Supersymmetry` its
field is `T.supercurrent z y 3 α`. -/
structure ChargeData (o : Ops V) (T : Theory V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H) (J : Fin 2 → V) (X : V) (Y : Fin 2 → Fin 2 → V) (e : ℂ) : Prop where
  /-- Step 28: the charges with their adjoints, as integrals of the current. This needs that the vacuum energy is zero, Step 30 (a).
  For all smooth vectors this is more than Step 28 says, and it is not true for the theory of the notes. -/
  adjoint : ∀ α (ψ χ : T.domain), ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ
  charge : ∀ α h, IsChargeSequence h → ∀ ψ χ : T.domain, Tendsto (fun R => ⟪(ψ:T.H), T.field (J α) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ)
  /-- Steps 28 and 29: translations, and a Weyl spinor. -/
  covariant : ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ → T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ
  /-- Steps 27 (a) and 29: the charges act on the adjoint current. Only the sum over `α` is needed. By Step 30 it is a field `X` and a number: `X` is
  `4 T₀₀` and derivatives, and `e` is a multiple of the vacuum energy. -/
  action : ∀ (f g : Test) (ψ χ : T.domain), (∀ x, g x = conj (f x)) →
    ∑ α, (⟪Qstar α ψ, (T.field (o.star (J α)) f χ : T.H)⟫_ℂ + ⟪(T.field (J α) g ψ : T.H), Q α χ⟫_ℂ) =
      ⟪(ψ:T.H), T.field X f χ⟫_ℂ + e * (∫ x, f x) * ⟪(ψ:T.H), χ⟫_ℂ
  /-- Step 23 (b): the integral of `T₀₀` is the energy, and the derivatives in `X` have no flux. One sequence of averages over balls is
  enough, and the other components of the momentum are not needed. -/
  energy : ∃ h, IsBallAverage h ∧ ∀ ψ χ : T.domain, Tendsto (fun R => ⟪(ψ:T.H), T.field X (h R) χ⟫_ℂ) atTop (𝓝 (4 * ⟪(ψ:T.H), T.momentum 3 χ⟫_ℂ))
  /-- Steps 27 (a) and 29: the charges act on the current itself. The result `Y α β` is a derivative without flux
  (`flux_zero`; again for all smooth vectors, which is more than the notes have). -/
  action_zero : ∀ α β (f g : Test) (ψ χ : T.domain), (∀ x, g x = conj (f x)) →
    ⟪Qstar α ψ, (T.field (J β) f χ : T.H)⟫_ℂ + ⟪(T.field (o.star (J β)) g ψ : T.H), Q α χ⟫_ℂ = ⟪(ψ:T.H), T.field (Y α β) f χ⟫_ℂ
  flux_zero : ∀ α β, ∃ h, IsBallAverage h ∧ ∀ ψ χ : T.domain, Tendsto (fun R => ⟪(ψ:T.H), T.field (Y α β) (h R) χ⟫_ℂ) atTop (𝓝 0)

/-- **R7. The algebra** (Step 30 (b)), in the form of `Paper.Supersymmetry`: the clauses `algebra`, `algebra_zero` and `vacuum`.

A theorem about `ChargeData`. The theory of the notes does not satisfy `ChargeData.charge`, so this does not supply Step 30 (b).

There is no hypothesis `e = 0`. By `charge`, `action` and `energy` the numbers `e * ∫ h R` converge. Here `∫ h R` is `∫ b` times an average of `(r+1)³`, so
these numbers are all zero, if `∫ b ≠ 0`. Step 30 (a) is used for `charge` (Step 28), not again here. All components of the momentum follow from the energy, because the charges are spinors. -/
def ChargeAlgebra : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T →
    ∀ (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H) (J : Fin 2 → V) (X : V) (Y : Fin 2 → Fin 2 → V) (e : ℂ), ChargeData o T Q Qstar J X Y e →
      (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ = 2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) ∧
      (∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Q β χ⟫_ℂ + ⟪Qstar β ψ, Q α χ⟫_ℂ = 0) ∧
      ∀ α (Ω : T.domain), (Ω:T.H) = T.vacuum → Q α Ω = 0 ∧ Qstar α Ω = 0

end
end TargetReconstruction
