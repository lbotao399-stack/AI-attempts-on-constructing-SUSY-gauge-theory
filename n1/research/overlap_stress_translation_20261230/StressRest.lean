import StressClaim

/-!
# The clauses in the original theory other than the stress action
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

/-- Original remaining hypotheses of GoT.SYM in source order.
The independent translation statement does not use these extra fields. -/
structure Rest (T : Theory) : Prop where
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
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  local_odd : ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)
  cyclic : ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors,
    ‖(T.U.energy k (v - w) : T.H)‖ < s
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  φ_dim : T.φ ∈ T.dim 6 ∧ T.φb ∈ T.dim 6
  R_dim : ∀ μ, T.R μ ∈ T.dim 6
  J_dim : ∀ μ α, T.J μ α ∈ T.dim 7 ∧ T.Jb μ α ∈ T.dim 7
  Θ_dim : ∀ μ ν, T.Θ μ ν ∈ T.dim 8
  chiral : ∀ α, T.δb α T.φ = 0 ∧ T.δ α T.φb = 0
  φ_star : ∃ c : ℂ, T.star T.φ = c • T.φb
  J_star : ∃ c : ℂ, ∀ α β γ,
    T.star (T.bi (fun μ => T.Jb μ γ) β α + T.bi (fun μ => T.Jb μ α) β γ) =
      c • (T.bi (fun μ => T.J μ γ) α β + T.bi (fun μ => T.J μ α) γ β)
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' =
    (2 * T.r * eps α β) • T.lamb β'
  Jb_trace : ∀ α β β', T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α =
    (2 * T.rb * epsd α β') • T.lam β
  trace : ∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR = -(T.rb / T.a) • T.F
  trace_mirror : ∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR = -(T.r / T.a) • T.Fb
  r_ne : T.r ≠ 0
  rb_ne : T.rb ≠ 0
  F_ne : T.F ≠ 0
  Fb_ne : T.Fb ≠ 0
  Θ_symm : ∀ μ ν, T.Θ μ ν = T.Θ ν μ
  Θ_conserved : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0
  Θ_star : ∀ μ ν, T.star (T.Θ μ ν) = (if μ = 0 ↔ ν = 0 then 1 else -1 : ℂ) • T.Θ μ ν
  curl_exact : ∃ B ∈ T.dim 8, T.LeftScalar 4 B ∧
    (∀ (t : ℂ) (D : SL2), D.1 = !![1, t; 0, 1] → T.rot (1, D) B = B) ∧ T.curl = T.δb 0 B
  rotation_trivial : ∀ n, ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → ∀ A,
    ∃ W ∈ T.dim n, T.rot (A, 1) V - V = T.δb 0 W
  expansion : ∀ n m, Nonempty (T.ShortDistance n m)
  ring : ∃ S : T.ShortDistance 6 6, T.RingRelation S
  condensate : ∃ v : ℂ, v ≠ 0 ∧ ∀ h : Test,
    ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x

theorem assemble (s : Seed T) (r : Rest T) (tr : Translates T) : SYM T where
  spectrum := r.spectrum
  vacuum_norm := r.vacuum_norm
  vacuum_trans := r.vacuum_trans
  vacuum_lor := r.vacuum_lor
  vacuum_unique := r.vacuum_unique
  dim_mono := r.dim_mono
  dim_finite := r.dim_finite
  dim_top := r.dim_top
  der_dim := r.der_dim
  star_dim := r.star_dim
  rot_dim := r.rot_dim
  δ_dim := r.δ_dim
  rot_poly := r.rot_poly
  field_bound := r.field_bound
  field_injective := s.field_injective
  field_star := r.field_star
  field_der := s.field_der
  field_trans := r.field_trans
  field_lor := s.field_lor
  local_even := s.local_even
  local_odd := r.local_odd
  cyclic := r.cyclic
  a_pos := s.a_pos
  charge_star := s.charge_star
  charge_vacuum := r.charge_vacuum
  charge_anti := r.charge_anti
  charge_mixed := s.charge_mixed
  charge_lor := s.charge_lor
  variation := s.variation
  φ_dim := r.φ_dim
  R_dim := r.R_dim
  J_dim := r.J_dim
  Θ_dim := r.Θ_dim
  φ_scalar := s.φ_scalar
  R_vector := s.R_vector
  chiral := r.chiral
  φ_star := r.φ_star
  J_star := r.J_star
  δR := s.δR
  δbR := s.δbR
  J_trace := r.J_trace
  Jb_trace := r.Jb_trace
  δbJ := s.δbJ
  δJb := s.δJb
  trace := r.trace
  trace_mirror := r.trace_mirror
  r_ne := r.r_ne
  rb_ne := r.rb_ne
  F_ne := r.F_ne
  Fb_ne := r.Fb_ne
  Θ_symm := r.Θ_symm
  Θ_conserved := r.Θ_conserved
  Θ_star := r.Θ_star
  stress_charge := tr
  curl_exact := r.curl_exact
  rotation_trivial := r.rotation_trivial
  expansion := r.expansion
  ring := r.ring
  condensate := r.condensate

theorem seed_of (u : SYM T) : Seed T where
  field_injective := u.field_injective
  field_der := u.field_der
  field_lor := u.field_lor
  local_even := u.local_even
  a_pos := u.a_pos
  charge_star := u.charge_star
  charge_mixed := u.charge_mixed
  charge_lor := u.charge_lor
  variation := u.variation
  φ_scalar := u.φ_scalar
  R_vector := u.R_vector
  δR := u.δR
  δbR := u.δbR
  δbJ := u.δbJ
  δJb := u.δJb

theorem rest_of (u : SYM T) : Rest T where
  spectrum := u.spectrum
  vacuum_norm := u.vacuum_norm
  vacuum_trans := u.vacuum_trans
  vacuum_lor := u.vacuum_lor
  vacuum_unique := u.vacuum_unique
  dim_mono := u.dim_mono
  dim_finite := u.dim_finite
  dim_top := u.dim_top
  der_dim := u.der_dim
  star_dim := u.star_dim
  rot_dim := u.rot_dim
  δ_dim := u.δ_dim
  rot_poly := u.rot_poly
  field_bound := u.field_bound
  field_star := u.field_star
  field_trans := u.field_trans
  local_odd := u.local_odd
  cyclic := u.cyclic
  charge_vacuum := u.charge_vacuum
  charge_anti := u.charge_anti
  φ_dim := u.φ_dim
  R_dim := u.R_dim
  J_dim := u.J_dim
  Θ_dim := u.Θ_dim
  chiral := u.chiral
  φ_star := u.φ_star
  J_star := u.J_star
  J_trace := u.J_trace
  Jb_trace := u.Jb_trace
  trace := u.trace
  trace_mirror := u.trace_mirror
  r_ne := u.r_ne
  rb_ne := u.rb_ne
  F_ne := u.F_ne
  Fb_ne := u.Fb_ne
  Θ_symm := u.Θ_symm
  Θ_conserved := u.Θ_conserved
  Θ_star := u.Θ_star
  curl_exact := u.curl_exact
  rotation_trivial := u.rotation_trivial
  expansion := u.expansion
  ring := u.ring
  condensate := u.condensate

#print axioms LocalStress.Rest
#print axioms LocalStress.assemble
#print axioms LocalStress.seed_of
#print axioms LocalStress.rest_of
end LocalStress
