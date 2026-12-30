import GoT.Compat
import GoT.Stmt.LabelAlgebra
import GoT.Stmt.AdjointAlgebra
import GoT.Stmt.StaticField
import GoT.Stmt.VacuumValue
import GoT.Stmt.AxialReal

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
namespace GoT.AxialReal
open Theory
variable {T : Theory}

theorem static_of_dd (V : T.L) (z : ∀ α β, T.dd α β V = 0) : T.Static V := by
  have a := z 0 0; have b := z 0 1; have c := z 1 0; have d := z 1 1
  simp only [Theory.dd, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply] at a b c d
  simp [tm, pauli] at a b c d
  intro μ
  fin_cases μ
  · change T.der 0 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (1/2:ℂ) • a + (1/2:ℂ) • d
  · change T.der 1 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (I/2:ℂ) • b + (I/2:ℂ) • c
  · change T.der 2 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (-1/2:ℂ) • b + (1/2:ℂ) • c
  · change T.der 3 V = 0
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (I/2:ℂ) • a - (I/2:ℂ) • d

/-- A static label with zero vacuum value is zero. -/
theorem zero_of_static (S : Stmt.StaticField) (h : Core T) {vev : T.L →ₗ[ℂ] ℂ}
    (e : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x)
    (V : T.L) (s : T.Static V) (z : vev V = 0) : V = 0 := by
  obtain ⟨c, hc⟩ := S T h V s
  refine h.field_injective V fun f _ => ?_
  have k := e V f
  rw [hc f, z, zero_mul] at k
  have n : ⟪(T.Ω : T.H), (T.Ω : T.H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h.vacuum_norm]; simp
  have k' : c * ∫ x, f x = 0 := by
    rwa [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, Module.End.one_apply, n, mul_one] at k
  rw [hc f, k', zero_smul]


/-- `2 ∂·R` in spinor components. -/
theorem two_div (T : Theory) : (2 : ℂ) • T.divR = T.dd 0 0 (T.bi T.R 1 1) + T.dd 1 1 (T.bi T.R 0 0) -
    T.dd 0 1 (T.bi T.R 1 0) - T.dd 1 0 (T.bi T.R 0 1) := by
  simp only [Theory.divR, Theory.dd, Theory.bi, Fin.sum_univ_four, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul]
  simp [tm, pauli]
  match_scalars <;> ring_nf <;> simp <;> norm_num

theorem rot_half (h : Core T) (α β) : T.rot (-1, 1) (T.bi T.R α β) = -T.bi T.R α β := by
  rw [h.R_vector]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two]

theorem par_R (h : Core T) (α β) : T.par (T.bi T.R α β) = T.bi T.R α β := by
  rw [Theory.par, h.R_vector]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two]

theorem axial (L : Stmt.LabelAlgebra) (A : Stmt.AdjointAlgebra) (S : Stmt.StaticField)
    (Z : Stmt.VacuumValue) : Stmt.AxialReal := fun T h => by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  obtain ⟨-, -, -, anti, antb, mixed, comm, -⟩ := L T h
  obtain ⟨inv, -, sdd, sδ, -⟩ := A T h
  obtain ⟨vev, ev, -, vq, vr, vs⟩ := Z T h
  obtain ⟨c, hc⟩ := h.J_star
  obtain ⟨u, hu⟩ := h.φ_star
  have pφ : T.par T.φ = T.φ := (h.φ_scalar _).1
  have pφb : T.par T.φb = T.φb := (h.φ_scalar _).2
  have sq (α V) : T.δ α (T.δ α V) = 0 := by
    have := anti α α V
    rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at this
  have sqb (α V) : T.δb α (T.δb α V) = 0 := by
    have := antb α α V
    rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at this
  have t01 (α V) : T.δ α (T.δ 0 (T.δ 1 V)) = 0 := by
    fin_cases α
    · exact sq 0 _
    · have := anti 1 0 (T.δ 1 V)
      rwa [sq, map_zero, add_zero] at this
  have b01 (α V) : T.δb α (T.δb 0 (T.δb 1 V)) = 0 := by
    fin_cases α
    · exact sqb 0 _
    · have := antb 1 0 (T.δb 1 V)
      rwa [sqb, map_zero, add_zero] at this
  have dF (α) : T.δ α T.F = 0 := by rw [Theory.F, Theory.lam, map_smul, t01, smul_zero]
  have slam (α) : T.star (T.lam α) = u • T.lamb α := by
    rw [Theory.lam, (sδ _ _).1, pφ, hu, map_smul]; rfl
  have parδ := (L T h).2.1
  have sF : T.star T.F = u • T.Fb := by
    rw [Theory.F, Theory.Fb, LinearMap.map_smulₛₗ, (sδ _ _).1, Theory.lam, (parδ _ _).1, pφ,
      map_neg, (sδ _ _).1, pφ, hu, map_neg, map_smul, map_smul, Theory.lamb, map_ofNat]
    module
  have dsFb (α) : T.δ α (T.star T.Fb) = 0 := by
    simp only [Theory.Fb, LinearMap.map_smulₛₗ, (sδ _ _).2, Theory.lamb, (parδ _ _).2, pφb,
      map_neg, map_smul, t01, neg_zero, smul_zero]
  -- step 0 : `Fb` is not killed by both `δ`
  have ne : ∃ α, T.δ α T.Fb ≠ 0 := by
    by_contra q
    push_neg at q
    refine h.Fb_ne (zero_of_static S h ev _ (static_of_dd _ fun α β => ?_) ?_)
    · have m := mixed α β T.Fb
      have : T.δb β T.Fb = 0 := by rw [Theory.Fb, Theory.lamb, map_smul, b01, smul_zero]
      rw [q, this, map_zero, map_zero, add_zero] at m
      exact (smul_eq_zero.mp m.symm).resolve_left a0
    · rw [Theory.Fb, map_smul, (vq 0 _).2, smul_zero]
  obtain ⟨α, ne⟩ := ne
  -- step 1 : the four trace equations fix the constant of `φ_star`
  have sτ : T.star (∑ μ, T.Θ μ μ) = ∑ μ, T.Θ μ μ := by
    rw [map_sum]; exact Finset.sum_congr rfl fun μ _ => by simp [h.Θ_star]
  have e1 := congrArg (T.δ α) (congrArg T.star h.trace)
  have e2 := congrArg (T.δ α) h.trace_mirror
  have e3 := congrArg (T.δ α) h.trace
  have e4 := congrArg (T.δ α) (congrArg T.star h.trace_mirror)
  simp only [map_add, map_sub, map_neg, neg_smul, map_smul, LinearMap.map_smulₛₗ, sτ, sF, dF, dsFb, smul_zero,
    neg_zero, map_div₀, conj_ofReal, map_ofNat] at e1 e2 e3 e4
  have k1 : conj T.rb * u = T.r := by
    have : (conj T.rb * u - T.r) • T.δ α T.Fb = 0 := by
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        (T.a : ℂ) • (e1 + e4 - e2 - e3)
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right ne)
  -- step 2 : variation of the adjoint current
  have v (γ b b') : T.δ γ (T.star (T.bi T.R b b')) = -c • T.δ γ (T.bi T.R b' b) -
      ((c * T.r + conj T.rb * u) / 3 * eps γ b') • T.lamb b := by
    have x := (sδ γ (T.bi T.R b b')).2
    rw [par_R h] at x
    have y := hc γ b b'
    have t := congrArg T.star (h.Jb_trace γ b b')
    have w := h.J_trace γ b' b
    have g : conj (epsd γ b') = -eps γ b' := by
      fin_cases γ <;> fin_cases b' <;> simp [epsd, eps]
    rw [← x, h.δbR, h.δR]
    simp only [map_add, map_sub, map_neg, LinearMap.map_smulₛₗ, slam, map_mul, map_div₀, map_ofNat, g] at y t ⊢
    have y' := hc b' b γ
    simp only [map_add] at y'
    linear_combination (norm := (match_scalars <;> ring)) (-1/2:ℂ) • t - (1/2:ℂ) • y' + (c/2) • w
  -- step 3 : divergence
  have dFb : T.δ α T.Fb = (-2 * T.a : ℂ) • (T.dd α 0 (T.lamb 1) - T.dd α 1 (T.lamb 0)) := by
    have m1 := mixed α 0 (T.δb 1 T.φb)
    have m2 := mixed α 1 T.φb
    rw [(h.chiral α).2, map_zero, add_zero] at m2
    have m2' := congrArg (T.δb 0) m2
    have cdb (a b γ V) : T.δb γ (T.dd a b V) = T.dd a b (T.δb γ V) := by
      simp [Theory.dd, map_sum, (comm _ _ _).2]
    rw [map_smul, cdb] at m2'
    rw [Theory.Fb, map_smul, Theory.lamb, Theory.lamb]
    linear_combination (norm := module) (-2:ℂ) • m1 + (2:ℂ) • m2'
  have cd (a b γ V) : T.δ γ (T.dd a b V) = T.dd a b (T.δ γ V) := by
    simp [Theory.dd, map_sum, (comm _ _ _).1]
  have D := congrArg (T.δ α) (two_div T)
  have D' := congrArg (T.δ α) (congrArg T.star (two_div T))
  simp only [map_add, map_sub, map_smul, LinearMap.map_smulₛₗ, sdd, map_neg, cd, v, map_ofNat] at D D'
  have k2 : (c * T.r + conj T.rb * u) = 0 := by
    have : (c * T.r + conj T.rb * u) • T.δ α T.Fb = 0 := by
      have key : (2:ℂ) • T.δ α (T.star T.divR) = (2 * c : ℂ) • T.δ α T.divR +
          (-(c * T.r + conj T.rb * u) / (6 * T.a)) • T.δ α T.Fb := by
        rw [dFb]
        fin_cases α <;> simp [eps] at D D' ⊢ <;>
        linear_combination (norm := (match_scalars <;> field_simp <;> ring)) D' - c • D
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (-2*T.a:ℂ) • key +
        (4*T.a/3:ℂ) • (e1 - e4) - (4*T.a*c/3:ℂ) • (e3 - e2)
    exact (smul_eq_zero.mp this).resolve_right ne
  have c1 : c = -1 := by
    rw [k1] at k2
    have : (c + 1) * T.r = 0 := by linear_combination k2
    linear_combination (mul_eq_zero.mp this).resolve_right h.r_ne
  -- step 4 : the difference is killed by all charges
  have q (γ b b') : T.δ γ (T.star (T.bi T.R b b')) = T.δ γ (T.bi T.R b' b) := by
    rw [v, k2, c1]; module
  have qb (γ b b') : T.δb γ (T.star (T.bi T.R b b')) = T.δb γ (T.bi T.R b' b) := by
    have x := (sδ γ (T.bi T.R b b')).1
    have y := (sδ γ (T.bi T.R b' b)).2
    rw [par_R h] at x y
    rw [← x, ← q γ b' b, ← y, inv]
  intro b b'
  refine sub_eq_zero.mp (zero_of_static S h ev _ (static_of_dd _ fun γ γ' => ?_) ?_)
  · have m := mixed γ γ' (T.star (T.bi T.R b b') - T.bi T.R b' b)
    rw [map_sub (T.δ γ), map_sub (T.δb γ'), q, qb, sub_self, sub_self, map_zero, map_zero, add_zero] at m
    exact (smul_eq_zero.mp m.symm).resolve_left a0
  · have z (b b') : vev (T.bi T.R b b') = 0 := by
      have := vr (-1, 1) (T.bi T.R b b')
      rw [rot_half h, map_neg] at this
      linear_combination (-1/2:ℂ) * this
    rw [map_sub, vs, z, z]; simp

end GoT.AxialReal

theorem GoT.Proof.AxialReal : GoT.Stmt.LabelAlgebra → GoT.Stmt.AdjointAlgebra → GoT.Stmt.StaticField →
    GoT.Stmt.VacuumValue → GoT.Stmt.AxialReal := GoT.AxialReal.axial
