import Compression

/-!
# Ordered four-slot coefficient on periodic magnetic sites

Use the columns u, -J u, v, -J v in that order. Each profile
compresses to H. The six upper entries of H J are paired by
12·34 - 13·24 + 14·23, in both orders.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site advance)
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def partner (J : E → E) (v : ι → E) : ι → E := fun i => -J (v i)

omit [Fintype ι] in
theorem partner_properties (J : E → E)
    (anti : ∀ x y, ⟪J x,J y⟫_ℂ = star ⟪x,y⟫_ℂ) (sq : ∀ x, J (J x) = -x)
    (v : ι → E) (i : ι) : ⟪v i,partner J v i⟫_ℂ = 0 ∧ ‖partner J v i‖ = ‖v i‖ := by
  have h := anti (J (v i)) (v i)
  rw [sq, inner_neg_left, Complex.star_def, inner_conj_symm] at h
  have p := anti (v i) (v i)
  simp [inner_self_eq_norm_sq_to_K] at p
  have pp : ‖J (v i)‖^2 = ‖v i‖^2 := by exact_mod_cast p
  unfold partner
  rw [inner_neg_right,norm_neg]
  refine ⟨?_,?_⟩
  · apply Complex.ext
    · have e := congrArg Complex.re h
      simp only [Complex.neg_re] at e
      simp only [Complex.neg_re,Complex.zero_re]
      linarith
    · have e := congrArg Complex.im h
      simp only [Complex.neg_im] at e
      simp only [Complex.neg_im,Complex.zero_im]
      linarith
  · nlinarith [norm_nonneg (J (v i)),norm_nonneg (v i)]

theorem partner_cross (J : E → E)
    (anti : ∀ x y, ⟪J x,J y⟫_ℂ = star ⟪x,y⟫_ℂ) (sq : ∀ x, J (J x) = -x)
    (f : ι → ℝ) (u v : ι → E) :
    coeff f (partner J u) (partner J v) = coeff f v u ∧
    coeff f (partner J u) v = -coeff f (partner J v) u := by
  constructor
  · simp [coeff,partner,anti,inner_conj_symm]
  · unfold coeff
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := anti (u i) (J (v i))
    rw [sq,inner_neg_right,Complex.star_def,inner_conj_symm] at h
    simp only [partner, inner_neg_left, h, mul_neg, neg_neg]

def slotPair (f g : ι → ℝ) (u u' v v' : ι → E) : ℂ :=
    coeff f u u * coeff g v v + coeff g u u * coeff f v v -
      ((-coeff f u v') * coeff g u' v + (-coeff g u v') * coeff f u' v) +
      (coeff f u v * (-coeff g u' v') + coeff g u v * (-coeff f u' v'))

theorem slotPair_eq (J : E → E)
    (anti : ∀ x y, ⟪J x,J y⟫_ℂ = star ⟪x,y⟫_ℂ) (sq : ∀ x, J (J x) = -x)
    (f g : ι → ℝ) (u v : ι → E) :
    slotPair f g u (partner J u) v (partner J v) =
      (polarized f g u v (partner J v) : ℂ) := by
  obtain ⟨a,b⟩ := partner_cross J anti sq f u v
  obtain ⟨c,d⟩ := partner_cross J anti sq g u v
  unfold slotPair polarized
  rw [a,b,c,d, ← coeff_conj f v u, ← coeff_conj g v u, ← coeff_conj f (partner J v) u,
    ← coeff_conj g (partner J v) u]
  simp only [weight_self, Complex.star_def]
  apply Complex.ext <;> simp <;> ring

variable {n : ℕ} [NeZero n]

def gridProbe (n : ℕ) (r : ℝ) (K : ℕ) : Site n → ℝ :=
  fun i => profile (gridAngle K i + r)

theorem grid_pair_margin (S : Submodule ℂ (Site n → E))
    (T : Site n → E → E) (isom : ∀ i x, ‖T i x‖ = ‖x‖) {C : ℝ} (hC : 0 < C)
    (grad : ∀ a ∈ S, (n:ℝ)^2 * (∑ i, ‖T i (a (advance i 0)) - a i‖^2) ≤
      C^2 * ∑ i, ‖a i‖^2) {k K : ℕ} (side : n = 4*k*K) (scale : 6*C ≤ K)
    (J : E → E) (anti : ∀ x y, ⟪J x,J y⟫_ℂ = star ⟪x,y⟫_ℂ) (sq : ∀ x, J (J x) = -x)
    (u v : Site n → E) (hu : u ∈ S) (hv : v ∈ S) (hv' : partner J v ∈ S)
    (eu : weight 1 u = 1) (ev : weight 1 v = 1)
    (pu : coeff 1 v u = 0) (pu' : coeff 1 (partner J v) u = 0) :
    ∃ b : ℝ, slotPair (gridProbe n 0 K) (gridProbe n Real.pi K)
      u (partner J u) v (partner J v) = (b : ℂ) ∧ 1/32 ≤ b ∧
      ∀ err : ℂ, ‖err‖ ≤ 1/64 → 1/64 ≤ ((b:ℂ) + err).re := by
  have lower (r : ℝ) (a) (ha : a ∈ S) : weight 1 a / 8 ≤ weight (gridProbe n r K) a := by
    rw [unit_weight]
    exact grid_capture a T isom hC (grad a ha) side scale r
  have bound := pair_bound S _ _ (lower 0) (lower Real.pi) u v (partner J v)
    hu hv hv' eu ev pu pu' (fun i => (partner_properties J anti sq v i).1)
    (fun i => (partner_properties J anti sq v i).2)
  refine ⟨_,slotPair_eq J anti sq _ _ u v,bound,?_⟩
  intro err he
  rw [Complex.add_re,Complex.ofReal_re]
  linarith [neg_le_abs err.re, Complex.abs_re_le_norm err]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.partner_properties
#print axioms XuGap.MagneticGrid.partner_cross
#print axioms XuGap.MagneticGrid.slotPair_eq
#print axioms XuGap.MagneticGrid.grid_pair_margin
