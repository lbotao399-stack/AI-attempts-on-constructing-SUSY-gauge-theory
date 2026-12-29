import BalanceData

/-!
# The remaining physical premises for applying the conditional mass gap theorem
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

structure Additional (T : Theory) : Prop where
  spectrum : T.U.SpectrumIn forwardCone
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  vacuum_lor : ∀ A, T.U.lor A T.Ω = T.Ω
  vacuum_unique : ∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}
  dim_mono : Monotone T.dim
  dim_finite : ∀ n, FiniteDimensional ℂ (T.dim n)
  dim_top : ∀ V, ∃ n, V ∈ T.dim n
  star_dim : ∀ n, ∀ V ∈ T.dim n, T.star V ∈ T.dim n
  rot_dim : ∀ g n, ∀ V ∈ T.dim n, T.rot g V ∈ T.dim n
  rot_poly : ∀ (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (T.rot (A, B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2
  local_odd : ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)
  cyclic : ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors,
    ‖(T.U.energy k (v - w) : T.H)‖ < s
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  φ_star : ∃ c : ℂ, T.star T.φ = c • T.φb
  J_star : ∃ c : ℂ, ∀ α β γ,
    T.star (T.bi (fun μ => T.Jb μ γ) β α + T.bi (fun μ => T.Jb μ α) β γ) =
      c • (T.bi (fun μ => T.J μ γ) α β + T.bi (fun μ => T.J μ α) γ β)
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' =
    (2 * T.r * eps α β) • T.lamb β'
  Jb_trace : ∀ α β β', T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α =
    (2 * T.rb * epsd α β') • T.lam β
  r_ne : T.r ≠ 0
  rb_ne : T.rb ≠ 0
  F_ne : T.F ≠ 0
  Fb_ne : T.Fb ≠ 0
  Θ_symm : ∀ μ ν, T.Θ μ ν = T.Θ ν μ
  Θ_star : ∀ μ ν, T.star (T.Θ μ ν) = (if μ = 0 ↔ ν = 0 then 1 else -1 : ℂ) • T.Θ μ ν
  curl_exact : ∃ B ∈ T.dim 8, T.LeftScalar 4 B ∧
    (∀ (t : ℂ) (D : SL2), D.1 = !![1, t; 0, 1] → T.rot (1, D) B = B) ∧ T.curl = T.δb 0 B
  rotation_trivial : ∀ n, ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → ∀ A,
    ∃ W ∈ T.dim n, T.rot (A, 1) V - V = T.δb 0 W
  expansion : ∀ n m, Nonempty (T.ShortDistance n m)
  ring : ∃ S : T.ShortDistance 6 6, T.RingRelation S
  condensate : ∃ v : ℂ, v ≠ 0 ∧ ∀ h : Test,
    ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x

#print axioms CurrentBalance.Additional
end CurrentBalance
