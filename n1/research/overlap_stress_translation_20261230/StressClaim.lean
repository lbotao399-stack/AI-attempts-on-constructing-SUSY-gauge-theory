import GoT.Defs

/-!
# An independent target for translation by the localized stress tensor

The first fifteen hypotheses are copied from GoT.SYM. The other input
concerns only one supercurrent and a single compactly smeared field.
The output is the complete stress_charge field of the original interface.
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

structure Seed (T : Theory) : Prop where
  field_injective : ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0
  field_der : ∀ V μ (h h' : Test),
    (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) →
    T.field (T.der μ V) h = (if μ = 0 then -I else -1) • T.field V h'
  field_lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  local_even : ∀ V W, T.par V = V → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = T.field W g * T.field V f
  a_pos : 0 < T.a
  charge_star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ
  charge_lor : ∀ (A : SL2) α (v : T.U.smooth),
    T.U.lor A (T.Q α v) =
      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  variation : ∀ α V (h : Test), T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h
  φ_scalar : ∀ g, T.rot g T.φ = T.φ ∧ T.rot g T.φb = T.φb
  R_vector : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) =
    ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β'
  δR : ∀ α β β', T.δ α (T.bi T.R β β') =
    T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  δbR : ∀ α β β', T.δb α (T.bi T.R β β') =
    -T.bi (fun μ => T.Jb μ α) β β' + (4 * T.rb / 3 * epsd α β') • T.lam β
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
  δJb : ∀ α μ α', T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

def Ward (T : Theory) : Prop :=
  ∀ (ρ τ r : ℝ), 0 < ρ → 0 < τ → 2 * ρ + τ < r →
    ∀ (η : ℝ → ℝ) (χ : (Fin 3 → ℝ) → ℝ) (f : Test),
    ContDiff ℝ ∞ η → ContDiff ℝ ∞ χ → HasCompactSupport η → HasCompactSupport χ →
    tsupport η ⊆ Set.Icc (-τ) τ → (∫ t, η t) = 1 →
    (∀ y : Fin 3 → ℝ, ∑ k, y k ^ 2 ≤ r ^ 2 → χ y = 1) →
    (∀ x, f x = ((η (x 0) * χ fun k => x k.succ : ℝ) : ℂ)) →
    ∀ V (h : Test), HasCompactSupport h → InDiamond ρ h → ∀ α,
      T.field (T.J 0 α) f * T.field V h - T.field (T.par V) h * T.field (T.J 0 α) f =
        T.field (T.δ α V) h ∧
      T.field (T.Jb 0 α) f * T.field V h - T.field (T.par V) h * T.field (T.Jb 0 α) f =
        T.field (T.δb α V) h

def Translates (T : Theory) : Prop :=
  ∀ ν V (h f : Test) (ρ τ r : ℝ), InDiamond ρ h → 2 * ρ + τ < r →
    ChargeProfile τ r f →
    T.field (T.momentumDensity ν) f * T.field V h - T.field V h * T.field (T.momentumDensity ν) f =
      T.U.P ν * T.field V h - T.field V h * T.U.P ν

def Claim : Prop := ∀ {T : Theory}, Seed T → Ward T → Translates T

#print axioms LocalStress.Seed
#print axioms LocalStress.Ward
#print axioms LocalStress.Translates
#print axioms LocalStress.Claim
end LocalStress
