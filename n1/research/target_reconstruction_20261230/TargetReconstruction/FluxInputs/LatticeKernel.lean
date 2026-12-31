import TargetReconstruction.FluxInputs.LatticeOne
import TargetReconstruction.WardInputs.OperatorWords

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Ω : T.domain} {J : V} {D : V →ₗ[ℂ] V}

/-- The test function enters the vacuum vector linearly. -/
def vec (W : Wightman o T) (Ω : T.domain) (v : V) : Test →ₗ[ℂ] T.domain where
  toFun f := T.field v f Ω
  map_add' f g := by simpa using W.linear v 1 f g Ω
  map_smul' z f := by
    have h : T.field v 0 Ω = 0 := by simpa using W.linear v 1 0 0 Ω
    simpa [h] using W.linear v z f 0 Ω

def K (W : Wightman o T) (Ω : T.domain) (J : V) (f g : Test) : ℂ :=
  ⟪vec W Ω J g, vec W Ω J f⟫_ℂ + ⟪vec W Ω (o.star J) f, vec W Ω (o.star J) g⟫_ℂ

variable (W : Wightman o T)
include W

/-- Exchanging the two tests conjugates the form. -/
theorem herm (Ω : T.domain) (J : V) (f g : Test) :
    conj (K W Ω J f g) = K W Ω J g f := by simp [K, inner_conj_symm]

/-- The diagonal is the sum of squared field norms. -/
theorem diag (Ω : T.domain) (J : V) (f : Test) :
    (K W Ω J f f).re = size o T Ω J f := by
  rw [K, add_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ofReal_re]
  rfl

/-- The form distributes over a finite sum in its first argument. -/
theorem sum_left {ι : Type} (Ω : T.domain) (J : V) (s : Finset ι) (f : ι → Test) (g : Test) :
    K W Ω J (∑ i ∈ s, f i) g = ∑ i ∈ s, K W Ω J (f i) g := by
  simp only [K, map_sum, inner_sum, sum_inner, Finset.sum_add_distrib]

/-- Taking the diagonal of a sum gives a double sum. -/
theorem double {ι : Type} (Ω : T.domain) (J : V) (s : Finset ι) (f : ι → Test) :
    size o T Ω J (∑ i ∈ s, f i) = ∑ i ∈ s, ∑ j ∈ s, (K W Ω J (f i) (f j)).re := by
  rw [← diag W, sum_left, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← herm W, sum_left, map_sum, re_sum]
  simp only [herm]

/-- Real weights factor out of the two arguments. -/
theorem weight (Ω : T.domain) (J : V) (a b : ℝ) (f g : Test) :
    (K W Ω J ((a : ℂ) • f) ((b : ℂ) • g)).re = a * b * (K W Ω J f g).re := by
  simp only [K, map_smul, inner_smul_left, inner_smul_right, conj_ofReal, add_re, mul_re, ofReal_re, ofReal_im]
  ring

/-- The Cauchy inequality bounds the real part by half the two diagonal values. -/
theorem cross (Ω : T.domain) (J : V) (f g : Test) :
    |(K W Ω J f g).re| ≤ (size o T Ω J f + size o T Ω J g) / 2 := by
  have b (x y : T.domain) : |(⟪x,y⟫_ℂ).re| ≤ ‖x‖ * ‖y‖ :=
    (abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [K, add_re]
  refine (abs_add_le _ _).trans ((add_le_add (b _ _) (b _ _)).trans ?_)
  change _ ≤ (‖vec W Ω J f‖^2 + ‖vec W Ω (o.star J) f‖^2 +
    (‖vec W Ω J g‖^2 + ‖vec W Ω (o.star J) g‖^2)) / 2
  nlinarith [sq_nonneg (‖vec W Ω J f‖ - ‖vec W Ω J g‖),
    sq_nonneg (‖vec W Ω (o.star J) f‖ - ‖vec W Ω (o.star J) g‖)]

/-- Separating the two pieces of a test costs a factor of two. -/
theorem split_size (Ω : T.domain) (J : V) (f g : Test) :
    size o T Ω J (f+g) ≤ 2 * (size o T Ω J f + size o T Ω J g) := by
  have h (v : V) : ‖vec W Ω v (f+g)‖^2 ≤ 2 * (‖vec W Ω v f‖^2 + ‖vec W Ω v g‖^2) := by
    rw [map_add]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖vec W Ω v f‖ - ‖vec W Ω v g‖)]
  have a := h J
  have b := h (o.star J)
  unfold size
  refine (add_le_add a b).trans_eq ?_
  simp only [vec, LinearMap.coe_mk, AddHom.coe_mk, Submodule.norm_coe]
  ring

/-- Simultaneous translations preserve vacuum matrix elements. -/
theorem move (hΩ : (Ω : T.H) = T.vacuum) (J : V) (a : Space) (f g : Test) :
    K W Ω J (f.compSubConstCLM ℂ a) (g.compSubConstCLM ℂ a) = K W Ω J f g := by
  have he : T.poincare a 1 (Ω : T.H) = Ω := by rw [hΩ, W.vacuum_invariant]
  have h (v : V) (p q : Test) :
      ⟪vec W Ω v (p.compSubConstCLM ℂ a), vec W Ω v (q.compSubConstCLM ℂ a)⟫_ℂ =
      ⟪vec W Ω v p, vec W Ω v q⟫_ℂ := by
    have e := (T.poincare a 1).inner_map_map (T.field v p Ω : T.H) (T.field v q Ω)
    rw [Ward.Orthogonal.translate_field W a v p he, Ward.Orthogonal.translate_field W a v q he] at e
    exact e
  rw [K, h, h]; rfl

/-- The field of the adjoint label is odd by parity covariance. -/
theorem parity (hj : o.par J = -J) {g : Test} (hg : ∀ x, g x = conj (g x)) (ψ : T.domain) :
    T.field (o.par (o.star J)) g ψ = -T.field (o.star J) g ψ := by
  apply ext_inner_left ℂ
  intro χ
  have h := Ward.Operator.par_adj W J g g hg χ ψ
  have adj : ⟪T.field J g χ, ψ⟫_ℂ = ⟪χ, T.field (o.star J) g ψ⟫_ℂ := W.adjoint J g g χ ψ hg
  rw [adj, hj, map_neg, map_neg] at h
  have e : T.field (-o.par (o.star J)) g ψ = -T.field (o.par (o.star J)) g ψ :=
    map_neg (W.labelMap g ψ) _
  rw [e, inner_neg_right] at h
  rw [inner_neg_right, h, neg_neg]

/-- On real tests the form is the vacuum anticommutator. -/
theorem anti (Ω : T.domain) (J : V) {f g : Test}
    (hf : ∀ x, f x = conj (f x)) (hg : ∀ x, g x = conj (g x)) :
    K W Ω J f g = ⟪Ω, T.field J f (T.field (o.star J) g Ω) +
      T.field (o.star J) g (T.field J f Ω)⟫_ℂ := by
  rw [inner_add_right, add_comm]
  exact congrArg₂ (· + ·) (W.adjoint J g g Ω _ hg) (Algebra.adj W J f f hf Ω _)

/-- The form vanishes for spacelike separated real tests. -/
theorem local_zero (Ω : T.domain) (hj : o.par J = -J) {f g : Test}
    (hf : ∀ x, f x = conj (f x)) (hg : ∀ x, g x = conj (g x))
    (sep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) :
    K W Ω J f g = 0 := by
  let v := o.star J - o.par (o.star J)
  have hv : o.par v = -v := by simp [v, Algebra.par_twice]
  have h (ψ : T.domain) : T.field v g ψ = (2 : ℂ) • T.field (o.star J) g ψ := by
    change W.labelMap g ψ (_ - _) = _
    rw [map_sub, two_smul]
    change T.field (o.star J) g ψ - T.field (o.par (o.star J)) g ψ = _
    rw [parity W hj hg, sub_neg_eq_add]
  have e := W.local_odd J v f g sep hj hv Ω
  rw [h, h, map_smul, ← smul_neg] at e
  rw [anti W Ω J hf hg, smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) e,
    neg_add_cancel, inner_zero_right]

/-- The commutator evaluates the row against a sufficiently large profile. -/
theorem row_value (hΩ : (Ω : T.H) = T.vacuum) (hj : o.par J = -J) (hd : Commutes o T J D)
    {τ ρ r : ℝ} {f g : Test} (ht : 0 ≤ τ) (hp : 0 ≤ ρ) (hr : τ + 2*ρ < r)
    (pf : IsProfile τ r f) (sg : ∀ x ∈ tsupport g, ‖x‖ ≤ ρ)
    (hf : ∀ x, f x = conj (f x)) (hg : ∀ x, g x = conj (g x)) (ig : ∫ x, g x = 1) :
    K W Ω J f g = number T (D (o.star J)) := by
  have h := hd τ ρ r f g ht hp hr pf sg (o.star J) Ω
  rw [parity W hj hg, sub_neg_eq_add] at h
  rw [anti W Ω J hf hg, h]
  exact one_point W hΩ _ g ig

end
end TargetReconstruction.Flux.Lattice

