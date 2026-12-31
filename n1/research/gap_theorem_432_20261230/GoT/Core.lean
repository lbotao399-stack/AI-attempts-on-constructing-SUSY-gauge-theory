import GoT.Defs

/-!
# `Core`: what the proof of the mass gap uses

`Core T` has the clauses of `SYM T`, with the same sources (see `GoT/Defs.lean`), but `expansion` only for two fields of
dimension at most 5 (index 10), not for all fields. `SYM.core` says that `SYM T` implies `Core T`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix

namespace GoT

structure Core (T : Theory) : Prop where
  spectrum : T.U.SpectrumIn forwardCone
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  vacuum_lor : ∀ A, T.U.lor A T.Ω = T.Ω
  vacuum_unique : ∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}
  dim_mono : Monotone T.dim
  dim_finite : ∀ n, FiniteDimensional ℂ (T.dim n)
  dim_top : ∀ V, ∃ n, V ∈ T.dim n
  der_dim : ∀ μ n, ∀ V ∈ T.dim n, T.der μ V ∈ T.dim (n + 2)
  star_dim : ∀ n, ∀ V ∈ T.dim n, T.star V ∈ T.dim n
  rot_dim : ∀ g n, ∀ V ∈ T.dim n, T.rot g V ∈ T.dim n
  δ_dim : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1)
  rot_poly : ∀ (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (T.rot (A, B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  field_injective : ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_der : ∀ V μ (h h' : Test),
    (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) →
    T.field (T.der μ V) h = (if μ = 0 then -I else -1) • T.field V h'
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  field_lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  local_even : ∀ V W, T.par V = V → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = T.field W g * T.field V f
  local_odd : ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)
  cyclic : ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors,
    ‖(T.U.energy k (v - w) : T.H)‖ < s
  a_pos : 0 < T.a
  charge_star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ
  charge_lor : ∀ (A : SL2) α (v : T.U.smooth),
    T.U.lor A (T.Q α v) =
      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  variation : ∀ α V (h : Test), T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h
  φ_dim : T.φ ∈ T.dim 6 ∧ T.φb ∈ T.dim 6
  R_dim : ∀ μ, T.R μ ∈ T.dim 6
  J_dim : ∀ μ α, T.J μ α ∈ T.dim 7 ∧ T.Jb μ α ∈ T.dim 7
  Θ_dim : ∀ μ ν, T.Θ μ ν ∈ T.dim 8
  φ_scalar : ∀ g, T.rot g T.φ = T.φ ∧ T.rot g T.φb = T.φb
  R_vector : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) =
    ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β'
  chiral : ∀ α, T.δb α T.φ = 0 ∧ T.δ α T.φb = 0
  φ_star : ∃ c : ℂ, T.star T.φ = c • T.φb
  J_star : ∃ c : ℂ, ∀ α β γ,
    T.star (T.bi (fun μ => T.Jb μ γ) β α + T.bi (fun μ => T.Jb μ α) β γ) =
      c • (T.bi (fun μ => T.J μ γ) α β + T.bi (fun μ => T.J μ α) γ β)
  δR : ∀ α β β', T.δ α (T.bi T.R β β') =
    T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  δbR : ∀ α β β', T.δb α (T.bi T.R β β') =
    -T.bi (fun μ => T.Jb μ α) β β' + (4 * T.rb / 3 * epsd α β') • T.lam β
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' =
    (2 * T.r * eps α β) • T.lamb β'
  Jb_trace : ∀ α β β', T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α =
    (2 * T.rb * epsd α β') • T.lam β
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
  δJb : ∀ α μ α', T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
  trace : ∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR = -(T.rb / T.a) • T.F
  trace_mirror : ∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR = -(T.r / T.a) • T.Fb
  r_ne : T.r ≠ 0
  rb_ne : T.rb ≠ 0
  F_ne : T.F ≠ 0
  Fb_ne : T.Fb ≠ 0
  Θ_symm : ∀ μ ν, T.Θ μ ν = T.Θ ν μ
  Θ_conserved : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0
  Θ_star : ∀ μ ν, T.star (T.Θ μ ν) = (if μ = 0 ↔ ν = 0 then 1 else -1 : ℂ) • T.Θ μ ν
  stress_charge : ∀ ν V (h f : Test) (ρ τ r : ℝ), InDiamond ρ h → 2 * ρ + τ < r →
    ChargeProfile τ r f →
    T.field (T.momentumDensity ν) f * T.field V h - T.field V h * T.field (T.momentumDensity ν) f =
      T.U.P ν * T.field V h - T.field V h * T.U.P ν
  curl_exact : ∃ B ∈ T.dim 8, T.LeftScalar 4 B ∧
    (∀ (t : ℂ) (D : SL2), D.1 = !![1, t; 0, 1] → T.rot (1, D) B = B) ∧ T.curl = T.δb 0 B
  rotation_trivial : ∀ n, ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → ∀ A,
    ∃ W ∈ T.dim n, T.rot (A, 1) V - V = T.δb 0 W
  expansion : Nonempty (T.ShortDistance 10 10)
  ring : ∃ S : T.ShortDistance 6 6, T.RingRelation S
  condensate : ∃ v : ℂ, v ≠ 0 ∧ ∀ h : Test,
    ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x

theorem SYM.core {T : Theory} (h : SYM T) : Core T :=
  { h with expansion := h.expansion 10 10 }

/-- A theorem that asks for `Core T` can be applied to `SYM T`. -/
instance {T : Theory} : Coe (SYM T) (Core T) := ⟨SYM.core⟩

end GoT
