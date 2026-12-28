import XuGap.Ward
import XuGap.ChargeSpectrum
import XuGap.TransferKernel
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
# Uniform vacuum separation, Xu v2, Appendix D.3

The bounded approximants are off-diagonal corners of graph projections.
The high projection is the complement of the kernel of a positive part.
Both constructions preserve the commutations needed for the small-region
estimate. No uniform bound on the approximants on the whole space is used.
-/

noncomputable section
open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
namespace XuGap
namespace D5

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Projection

private def proj (K : Submodule ℂ H) (h : IsClosed (K : Set H)) : H →L[ℂ] H :=
  letI : CompleteSpace K := h.completeSpace_coe
  K.subtypeL.comp K.orthogonalProjection

variable {K : Submodule ℂ H} (h : IsClosed (K : Set H))

private theorem proj_mem (x : H) : proj K h x ∈ K := by
  letI : CompleteSpace K := h.completeSpace_coe
  exact (K.orthogonalProjection x).property

private theorem proj_res (x : H) : x - proj K h x ∈ Kᗮ := by
  letI : CompleteSpace K := h.completeSpace_coe
  exact K.sub_orthogonalProjection_mem_orthogonal x

private theorem proj_fix {x : H} (hx : x ∈ K) : proj K h x = x := by
  letI : CompleteSpace K := h.completeSpace_coe
  exact Submodule.orthogonalProjection_eq_self_iff.mpr hx

private theorem proj_sa : (proj K h)† = proj K h := by
  letI : CompleteSpace K := h.completeSpace_coe
  exact (orthogonalProjection_isSelfAdjoint K).adjoint_eq

private theorem proj_le (x : H) : ‖proj K h x‖ ≤ ‖x‖ := by
  letI : CompleteSpace K := h.completeSpace_coe
  simpa only [one_mul] using K.orthogonalProjection.le_of_opNorm_le
    K.orthogonalProjection_norm_le x

private theorem proj_move (U V : H →L[ℂ] H)
    (dual : ∀ x y, ⟪U x, y⟫_ℂ = ⟪x, V y⟫_ℂ)
    (hu : ∀ x ∈ K, U x ∈ K) (hv : ∀ x ∈ K, V x ∈ K) (x : H) :
    proj K h (U x) = U (proj K h x) := by
  letI : CompleteSpace K := h.completeSpace_coe
  refine Submodule.eq_orthogonalProjection_of_mem_orthogonal (hu _ (proj_mem h x)) ?_
  rw [← map_sub, Submodule.mem_orthogonal']
  intro y hy
  rw [dual]
  exact (K.mem_orthogonal' _).mp (proj_res h x) _ (hv y hy)

end Projection

section Graph

/-- The graph relation for the adjoint on a specified vector. -/
private def DualAt (G : Submodule ℂ (H × H)) (y z : H) : Prop :=
  ∀ x w, (x, w) ∈ G → ⟪y, w⟫_ℂ = ⟪z, x⟫_ℂ

/-- Input and output symmetries reducing a graph. Use (U,U) for a
commutant unitary and (±Γ,Γ) for a homogeneous field. -/
private def Reduces (G : Submodule ℂ (H × H)) (U V : H →L[ℂ] H) : Prop :=
  (∀ x y, (x, y) ∈ G → (U x, V y) ∈ G) ∧
  (∀ x y, (x, y) ∈ G → ((U†) x, (V†) y) ∈ G)

private abbrev Two (H : Type*) := WithLp 2 (H × H)
private def ix : H →L[ℂ] Two H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp (inl ℂ H H)
private def iy : H →L[ℂ] Two H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp (inr ℂ H H)
private def block (U V : H →L[ℂ] H) : Two H →L[ℂ] Two H :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  e.symm.toContinuousLinearMap.comp ((U.prodMap V).comp e.toContinuousLinearMap)

omit [CompleteSpace H] in
private theorem ix_norm (x : H) : ‖ix x‖ = ‖x‖ := by
  have e := WithLp.prod_norm_sq_eq_of_L2 (ix x)
  change ‖ix x‖ ^ 2 = ‖x‖ ^ 2 + ‖(0 : H)‖ ^ 2 at e
  simpa using (sq_eq_sq₀ (norm_nonneg (ix x)) (norm_nonneg x)).mp (by simpa using e)

omit [CompleteSpace H] in
private theorem iy_norm (x : H) : ‖iy x‖ = ‖x‖ := by
  have e := WithLp.prod_norm_sq_eq_of_L2 (iy x)
  change ‖iy x‖ ^ 2 = ‖(0 : H)‖ ^ 2 + ‖x‖ ^ 2 at e
  exact (sq_eq_sq₀ (norm_nonneg (iy x)) (norm_nonneg x)).mp (by simpa using e)

private def scaled (G : Submodule ℂ (H × H)) (t : ℝ) : Submodule ℂ (Two H) :=
  G.comap (((ContinuousLinearMap.id ℂ H).prodMap ((t : ℂ)⁻¹ • ContinuousLinearMap.id ℂ H)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap).toLinearMap

variable {G : Submodule ℂ (H × H)} (hG : IsClosed (G : Set (H × H))) {t : ℝ}

omit [CompleteSpace H] in
include hG in
private theorem scaled_closed (t : ℝ) : IsClosed (scaled G t : Set (Two H)) :=
  hG.preimage (((ContinuousLinearMap.id ℂ H).prodMap ((t : ℂ)⁻¹ • ContinuousLinearMap.id ℂ H)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap).continuous

private def corner (G : Submodule ℂ (H × H)) (hG : IsClosed (G : Set (H × H))) (t : ℝ) :
    Two H →L[ℂ] Two H := proj (scaled G t) (scaled_closed hG t)

/-- Bounded regularization at positive scale t via the graph of tT. -/
private def regularize (G : Submodule ℂ (H × H)) (hG : IsClosed (G : Set (H × H))) (t : ℝ) :
    H →L[ℂ] H :=
  (t : ℂ)⁻¹ • (((snd ℂ H H).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap).comp
    ((corner G hG t).comp ix))

private theorem regularize_norm (ht : 0 < t) : ‖regularize G hG t‖ ≤ t⁻¹ := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  change ‖(t : ℂ)⁻¹ • (corner G hG t (ix x)).2‖ ≤ t⁻¹ * ‖x‖
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le H _).trans
    ((proj_le (scaled_closed hG t) (ix x)).trans_eq (ix_norm x))) (by positivity)

private theorem corner_dual {y z : H} (ht : 0 < t) (hy : DualAt G y z) :
    corner G hG t (iy y) = (t : ℂ) • corner G hG t (ix z) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ho : iy y - (t : ℂ) • ix z ∈ (scaled G t)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    change (u.1, (t : ℂ)⁻¹ • u.2) ∈ G at hu
    have eq := hy _ _ hu
    rw [inner_smul_right] at eq
    rw [inner_sub_left, inner_smul_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change (⟪(0 : H), u.1⟫_ℂ + ⟪y, u.2⟫_ℂ) -
      (starRingEnd ℂ) (t : ℂ) * (⟪z, u.1⟫_ℂ + ⟪(0 : H), u.2⟫_ℂ) = 0
    simp only [inner_zero_left, zero_add, add_zero, Complex.conj_ofReal, ← eq,
      mul_inv_cancel_left₀ ht', sub_self]
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  letI : CompleteSpace (scaled G t) := (scaled_closed hG t).completeSpace_coe
  exact congrArg (fun v : scaled G t => (v : Two H)) (Submodule.orthogonalProjection_eq_zero_iff.mpr ho)

private theorem corner_graph {x y : H} (ht : 0 < t) (hx : (x, y) ∈ G) :
    corner G hG t (ix x) + (t : ℂ) • corner G hG t (iy y) = ix x + (t : ℂ) • iy y := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [← map_smul, ← map_add]
  apply proj_fix
  change (x + (t : ℂ) • (0 : H), (t : ℂ)⁻¹ • ((0 : H) + (t : ℂ) • y)) ∈ G
  simpa only [smul_zero, add_zero, zero_add, inv_smul_smul₀ ht'] using hx

private theorem corner_adjoint {y z : H} (ht : 0 < t) (hy : DualAt G y z) :
    ((regularize G hG t)†) y = (corner G hG t (ix z)).1 := by
  apply ext_inner_right ℂ
  intro x
  have e : ⟪corner G hG t (iy y), ix x⟫_ℂ = ⟪iy y, corner G hG t (ix x)⟫_ℂ := by
    rw [← adjoint_inner_left (corner G hG t), show (corner G hG t)† = corner G hG t from proj_sa _]
  rw [corner_dual hG ht hy, inner_smul_left, Complex.conj_ofReal,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply] at e
  change (t : ℂ) * (⟪(corner G hG t (ix z)).1, x⟫_ℂ + ⟪(corner G hG t (ix z)).2, (0 : H)⟫_ℂ)
    = ⟪(0 : H), (corner G hG t (ix x)).1⟫_ℂ + ⟪y, (corner G hG t (ix x)).2⟫_ℂ at e
  simp only [inner_zero_left, inner_zero_right, zero_add, add_zero] at e
  rw [adjoint_inner_left]
  change ⟪y, (t : ℂ)⁻¹ • (corner G hG t (ix x)).2⟫_ℂ = _
  rw [inner_smul_right, ← e, inv_mul_cancel_left₀ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0)]

/-- Regularization preserves each graph symmetry, including the grading. -/
private theorem regularize_symmetry {U V : H →L[ℂ] H} (h : Reduces G U V) (t : ℝ) :
    V * regularize G hG t = regularize G hG t * U := by
  have move : ∀ (A B : H →L[ℂ] H), (∀ x y, (x, y) ∈ G → (A x, B y) ∈ G) →
      ∀ u ∈ scaled G t, block A B u ∈ scaled G t := by
    intro A B hab u hu
    change (A u.1, (t : ℂ)⁻¹ • B u.2) ∈ G
    rw [← map_smul]
    exact hab _ _ hu
  have dual : ∀ x y, ⟪block U V x, y⟫_ℂ = ⟪x, block (U†) (V†) y⟫_ℂ := by
    intro x y
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (adjoint_inner_right U x.1 y.1).symm
      (adjoint_inner_right V x.2 y.2).symm
  apply ContinuousLinearMap.ext
  intro x
  have e := proj_move (scaled_closed hG t) _ _ dual (move _ _ h.1) (move _ _ h.2) (ix x)
  have b : block U V (ix x) = ix (U x) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ H H).injective
    change (U x, V 0) = (U x, (0 : H))
    rw [map_zero]
  rw [b] at e
  change V ((t : ℂ)⁻¹ • (corner G hG t (ix x)).2) = (t : ℂ)⁻¹ • (corner G hG t (ix (U x))).2
  rw [map_smul]
  exact congrArg (fun u : Two H => (t : ℂ)⁻¹ • u.2) e.symm

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem sub_eq_neg_of_add_eq {a b c : H} (e : a + b = c) : a - c = -b := by
  rw [← e, sub_add_cancel_left]

/-- On x in the domain of T* T the error is at most t ‖T* T x‖. -/
private theorem regularize_bound {x y z : H} (ht : 0 < t) (hx : (x, y) ∈ G) (hy : DualAt G y z) :
    ‖regularize G hG t x - y‖ ≤ t * ‖z‖ := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e := congrArg (fun u : Two H => u.2) (corner_graph hG ht hx)
  change (corner G hG t (ix x)).2 + (t : ℂ) • (corner G hG t (iy y)).2 =
    (0 : H) + (t : ℂ) • y at e
  rw [zero_add] at e
  have e' : regularize G hG t x + (corner G hG t (iy y)).2 = y := by
    change (t : ℂ)⁻¹ • (corner G hG t (ix x)).2 + _ = y
    simpa only [smul_add, inv_smul_smul₀ ht'] using congrArg ((t : ℂ)⁻¹ • ·) e
  have ee : regularize G hG t x - y = -(corner G hG t (iy y)).2 := by
    exact sub_eq_neg_of_add_eq e'
  rw [ee, norm_neg, corner_dual hG ht hy]
  refine (WithLp.norm_snd_le H _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left ((proj_le (scaled_closed hG t) (ix z)).trans_eq
    (ix_norm z)) ht.le

/-- On Ω in the domain of T T*, the same operator works for the adjoint. -/
private theorem regularize_adjoint_bound {Ω v w : H} (ht : 0 < t)
    (hv : DualAt G Ω v) (hw : (v, w) ∈ G) :
    ‖((regularize G hG t)†) Ω - v‖ ≤ t * ‖w‖ := by
  have e := congrArg (fun u : Two H => u.1) (corner_graph hG ht hw)
  change (corner G hG t (ix v)).1 + (t : ℂ) • (corner G hG t (iy w)).1 =
    v + (t : ℂ) • (0 : H) at e
  rw [smul_zero, add_zero] at e
  rw [corner_adjoint hG ht hv, sub_eq_neg_of_add_eq e, norm_neg, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  exact (WithLp.norm_fst_le H _).trans ((proj_le (scaled_closed hG t) (iy w)).trans_eq (iy_norm w))

end Graph

section Spectral

/-- All symmetries are on the output space. For an odd smear the input
parity in the graph condition has the opposite sign. -/
private def EvenLocal (S : Set (H →L[ℂ] H)) (L : H →L[ℂ] H) : Prop :=
  ∀ U ∈ S, U * L = L * U

private theorem adj_mul (U V : H →L[ℂ] H) : (U * V)† = V† * U† :=
  adjoint_comp U V

private theorem adj_comm {U B : H →L[ℂ] H} (h : U * B = B * U)
    (hb : B† = B) : U† * B = B * U† := by
  simpa only [adj_mul, hb] using congrArg (fun T : H →L[ℂ] H => T†) h.symm

/-- Stone-Weierstrass on the real quasispectrum lets us work with the
whole commutant, without any unitary-generation hypothesis. -/
private theorem pos_comm {U B : H →L[ℂ] H} (h : U * B = B * U)
    (hb : IsSelfAdjoint B) : U * B⁺ = B⁺ * U := by
  let φ := cfcₙHom (R := ℝ) hb
  have hc : Continuous φ := cfcₙHom_continuous hb
  have hi : φ (.id rfl) = B := cfcₙHom_id hb
  have allf : ∀ f, U * φ f = φ f * U := by
    intro f
    induction f using ContinuousMapZero.induction_on_of_compact (s := quasispectrum ℝ B) rfl with
    | zero => rw [map_zero, zero_mul, mul_zero]
    | id => rw [hi, h]
    | star_id => rw [map_star, hi, hb, h]
    | add _ _ ha hb' => rw [map_add, add_mul, mul_add, ha, hb']
    | mul _ _ ha hb' => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb', mul_assoc]
    | smul _ _ ha => rw [map_smul, smul_mul_assoc, mul_smul_comm, ha]
    | frequently f hf =>
      exact hf.mem_of_closed (isClosed_eq (continuous_const.mul hc) (hc.mul continuous_const))
  rw [CFC.posPart_def, cfcₙ_apply _ B (ha := hb)]
  exact allf _

private def shift (A : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  A * A† - (s : ℂ) • (1 : H →L[ℂ] H)

private theorem shift_sa (A : H →L[ℂ] H) (s : ℝ) : IsSelfAdjoint (shift A s) := by
  exact (IsSelfAdjoint.mul_star_self A).sub (IsSelfAdjoint.smul
    (show IsSelfAdjoint (s : ℂ) from Complex.conj_ofReal s) (IsSelfAdjoint.one _))

private def lowSpace (A : H →L[ℂ] H) (s : ℝ) := LinearMap.ker ((shift A s)⁺).toLinearMap

private theorem low_closed (A : H →L[ℂ] H) (s : ℝ) :
    IsClosed (lowSpace A s : Set H) := ContinuousLinearMap.isClosed_ker ((shift A s)⁺)

private def low (A : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  proj (lowSpace A s) (low_closed A s)

/-- The open spectral cutoff 1_(s,∞)(AA*), realized as the support
projection of (AA* - s)⁺. A possible threshold eigenspace belongs to low. -/
private def high (A : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H := 1 - low A s

private theorem high_projection (A : H →L[ℂ] H) (s : ℝ) :
    (high A s)† = high A s ∧ high A s * high A s = high A s ∧ ‖high A s‖ ≤ 1 := by
  have hl : (low A s)† = low A s := proj_sa _
  have hll : low A s * low A s = low A s := by
    exact ContinuousLinearMap.ext fun x => proj_fix (low_closed A s) (proj_mem _ x)
  have he : (high A s)† = high A s := by
    rw [high, map_sub, hl, show (1 : H →L[ℂ] H)† = 1 from (IsSelfAdjoint.one _).adjoint_eq]
  have hi : high A s * high A s = high A s := by
    rw [high, sub_mul, one_mul, mul_sub, mul_one, hll, sub_self, sub_zero]
  refine ⟨he, hi, ?_⟩
  have h : ‖(high A s)† * high A s‖ = ‖high A s‖ * ‖high A s‖ :=
    norm_adjoint_comp_self _
  rw [he, hi] at h
  nlinarith [norm_nonneg (high A s)]

private theorem high_local {A : H →L[ℂ] H} {S : Set (H →L[ℂ] H)}
    (ha : EvenLocal S (A * A†)) (s : ℝ) : EvenLocal S (high A s) := by
  intro U hU
  have h : U * shift A s = shift A s * U := by
    rw [shift, mul_sub, sub_mul, ha U hU, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hp := pos_comm h (shift_sa A s)
  have hp' := adj_comm hp (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg _)).adjoint_eq
  have move : ∀ V : H →L[ℂ] H, V * (shift A s)⁺ = (shift A s)⁺ * V →
      ∀ x ∈ lowSpace A s, V x ∈ lowSpace A s := by
    intro V hv x hx
    change (shift A s)⁺ x = 0 at hx
    change ((shift A s)⁺ * V) x = 0
    rw [← hv, mul_apply, hx, map_zero]
  have hl : low A s * U = U * low A s := by
    exact ContinuousLinearMap.ext (proj_move (low_closed A s) U (U†)
      (fun x y => (adjoint_inner_right U x y).symm) (move U hp) (move _ hp'))
  rw [high, mul_sub, sub_mul, mul_one, one_mul, hl]

private theorem shift_form (A : H →L[ℂ] H) (s : ℝ) (x : H) :
    RCLike.re ⟪shift A s x, x⟫_ℂ = ‖(A†) x‖ ^ 2 - s * ‖x‖ ^ 2 := by
  rw [shift, sub_apply, mul_apply, smul_apply, one_apply, inner_sub_left,
    ← adjoint_inner_right A, inner_smul_left, Complex.conj_ofReal, map_sub,
    inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

private theorem shift_low (A : H →L[ℂ] H) (s : ℝ) {x : H} (hx : x ∈ lowSpace A s) :
    ‖(A†) x‖ ^ 2 ≤ s * ‖x‖ ^ 2 := by
  change (shift A s)⁺ x = 0 at hx
  rw [← sub_nonpos, ← shift_form, ← CFC.posPart_sub_negPart (shift A s) (shift_sa A s),
    sub_apply, hx, zero_sub, inner_neg_left, map_neg, neg_nonpos]
  exact ((nonneg_iff_isPositive _).mp (CFC.negPart_nonneg _)).inner_nonneg_left x

private theorem high_mem (A : H →L[ℂ] H) (s : ℝ) (x : H) :
    high A s x ∈ (lowSpace A s)ᗮ := proj_res (low_closed A s) x

private theorem shift_high (A : H →L[ℂ] H) (s : ℝ) {x : H} (hx : x ∈ (lowSpace A s)ᗮ) :
    shift A s x = (shift A s)⁺ x := by
  have hz : (shift A s)⁻ x = 0 := by
    apply ext_inner_right ℂ
    intro y
    have hy : (shift A s)⁻ y ∈ lowSpace A s := by
      change ((shift A s)⁺ * (shift A s)⁻) y = 0
      rw [CFC.posPart_mul_negPart, zero_apply]
    have ha := (IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg (shift A s))).adjoint_eq
    rw [inner_zero_left, ← adjoint_inner_right (shift A s)⁻, ha]
    exact ((lowSpace A s).mem_orthogonal' _).mp hx _ hy
  have e := congrArg (fun T : H →L[ℂ] H => T x)
    (CFC.posPart_sub_negPart (shift A s) (shift_sa A s))
  change (shift A s)⁺ x - (shift A s)⁻ x = _ at e
  rwa [hz, sub_zero, eq_comm] at e

private theorem high_energy (A : H →L[ℂ] H) (s : ℝ) (x : H) :
    s * ‖high A s x‖ ^ 2 ≤ ‖(A†) (high A s x)‖ ^ 2 := by
  rw [← sub_nonneg, ← shift_form, shift_high A s (high_mem A s x)]
  exact ((nonneg_iff_isPositive _).mp (CFC.posPart_nonneg _)).inner_nonneg_left _

private theorem orthogonal_images (A : H →L[ℂ] H) (s : ℝ) (x : H) :
    ⟪(A†) (high A s x), (A†) (low A s x)⟫_ℂ = 0 := by
  have hz : (shift A s)⁺ (low A s x) = 0 := proj_mem (low_closed A s) x
  have ho : ⟪high A s x, low A s x⟫_ℂ = 0 :=
    ((lowSpace A s).mem_orthogonal' _).mp (high_mem A s x) _ (proj_mem (low_closed A s) x)
  have hp : ⟪shift A s (high A s x), low A s x⟫_ℂ = 0 := by
    rw [shift_high A s (high_mem A s x), ← adjoint_inner_right (shift A s)⁺,
      (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg _)).adjoint_eq, hz, inner_zero_right]
  rw [shift, sub_apply, mul_apply, smul_apply, one_apply, inner_sub_left, inner_smul_left,
    ho, mul_zero, sub_zero] at hp
  rw [adjoint_inner_right]
  exact hp

/-- Markov bound on every vector, in particular on the vacuum. -/
private theorem high_expectation (A : H →L[ℂ] H) {s : ℝ} (hs : 0 < s) (x : H) :
    ‖high A s x‖ ^ 2 ≤ ‖(A†) x‖ ^ 2 / s := by
  rw [le_div_iff₀ hs, mul_comm]
  refine (high_energy A s x).trans ?_
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orthogonal_images A s x)
  rw [← map_add, high, sub_apply, one_apply, sub_add_cancel] at e
  simp only [← sq] at e
  rw [e]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The complementary part of A has norm at most √s, even when A is very large. -/
private theorem residual_norm (A : H →L[ℂ] H) {s : ℝ} (hs : 0 < s) :
    ‖(1 - high A s) * A‖ ≤ √s := by
  rw [high, sub_sub_cancel, ← adjoint.norm_map (low A s * A), adj_mul,
    show (low A s)† = low A s from proj_sa _]
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [mul_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hs.le]
  exact (shift_low A s (proj_mem (low_closed A s) x)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (proj_le (low_closed A s) x) 2) hs.le)
end Spectral

section Measurement

/-- D.2, needed only on even local orthogonal projections. The parameter
d includes the region radius in units where the energy cutoff is one. -/
private def SmallBall (S : Set (H →L[ℂ] H)) (P : H →L[ℂ] H) (Ω : H) (d : ℝ) : Prop :=
  ∀ L : H →L[ℂ] H, EvenLocal S L → L† = L → L * L = L → ‖L‖ ≤ 1 →
    ‖P * (L - ⟪Ω, L Ω⟫_ℂ • (1 : H →L[ℂ] H)) * P‖ ≤ d

private theorem expectation (Ω : H) {L : H →L[ℂ] H} (hl : L† = L) (hi : L * L = L) :
    ‖⟪Ω, L Ω⟫_ℂ‖ = ‖L Ω‖ ^ 2 := by
  have h : ⟪L Ω, L Ω⟫_ℂ = ⟪Ω, L Ω⟫_ℂ := by
    rw [← adjoint_inner_right L, hl, ← mul_apply, hi]
  rw [← h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

private theorem projected_norm {L P : H →L[ℂ] H} (hp : P† = P) (hl : L† = L)
    (hi : L * L = L) : ‖P * L‖ ^ 2 = ‖P * L * P‖ := by
  have e : ‖((P * L)†)† * (P * L)†‖ = ‖(P * L)†‖ * ‖(P * L)†‖ :=
    norm_adjoint_comp_self _
  rw [adjoint_adjoint, adjoint.norm_map, adj_mul, hl, hp, ← mul_assoc, mul_assoc P L L, hi] at e
  exact (sq _).trans e.symm

variable {S : Set (H →L[ℂ] H)} {P A : H →L[ℂ] H} {Ω : H} {d s : ℝ}

/-- Passage from the centered compression to the one-sided cutoff. -/
private theorem high_compression (hp : P† = P) (hc : ‖P‖ ≤ 1) (hb : SmallBall S P Ω d)
    (ha : EvenLocal S (A * A†)) (hs : 0 < s) :
    ‖P * high A s‖ ^ 2 ≤ d + ‖(A†) Ω‖ ^ 2 / s := by
  let L := high A s
  obtain ⟨hl, hi, hn⟩ := high_projection A s
  let B : H →L[ℂ] H := ⟪Ω, L Ω⟫_ℂ • (1 : H →L[ℂ] H)
  have e : ‖P * L * P - P * B * P‖ ≤ d := by
    have h := hb L (high_local ha s) hl hi hn
    rwa [mul_sub, sub_mul] at h
  have f : ‖P * B * P‖ ≤ ‖(A†) Ω‖ ^ 2 / s := by
    have h : ‖P * B * P‖ ≤ ‖B‖ := XuGap.compress_contracts P B hc
    refine h.trans ?_
    unfold B
    rw [norm_smul, expectation Ω hl hi]
    exact (mul_le_of_le_one_right (sq_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))).trans (high_expectation A hs Ω)
  rw [projected_norm hp hl hi]
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans e)).trans (add_le_add le_rfl f)

/-- D.3 splitting estimate. The first term uses the full column norm on
the given vector, with no intermediate energy compression. -/
private theorem split_bound (hp : P† = P) (hc : ‖P‖ ≤ 1) (hb : SmallBall S P Ω d)
    (ha : EvenLocal S (A * A†)) (hs : 0 < s) (x : H) :
    ‖P (A x)‖ ≤ √(d + ‖(A†) Ω‖ ^ 2 / s) * ‖A x‖ + √s * ‖x‖ := by
  let L := high A s
  have e : P (A x) = (P * L) (A x) + P (((1 - L) * A) x) := by
    rw [mul_apply, mul_apply, sub_apply, one_apply, map_sub, add_sub_cancel]
  have h : ‖P * L‖ ≤ √(d + ‖(A†) Ω‖ ^ 2 / s) :=
    Real.le_sqrt_of_sq_le (high_compression hp hc hb ha hs)
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((P * L).le_of_opNorm_le h _) ?_)
  have e' := P.le_of_opNorm_le hc (((1 - L) * A) x)
  rw [one_mul] at e'
  exact e'.trans (((1 - L) * A).le_of_opNorm_le (residual_norm A hs) x)
end Measurement

section CommonDomain

variable {D : Submodule ℂ H} {F J : Module.End ℂ D}

private def graph (F : Module.End ℂ D) : Submodule ℂ (H × H) :=
  (LinearMap.range (D.subtype.prod (D.subtype.comp F))).topologicalClosure

omit [CompleteSpace H] in
private theorem on_graph (F : Module.End ℂ D) (x : D) : ((x : H), (F x : H)) ∈ graph F :=
  Submodule.le_topologicalClosure _ (show ((x : H), (F x : H)) ∈
    LinearMap.range (D.subtype.prod (D.subtype.comp F)) from ⟨x, rfl⟩)

omit [CompleteSpace H] in
private theorem on_dual (pair : ∀ x y : D, ⟪(J x : H), (y : H)⟫_ℂ = ⟪(x : H), (F y : H)⟫_ℂ)
    (x : D) : DualAt (graph F) (x : H) (J x : H) := by
  let Z := {u : H × H | ⟪(x : H), u.2⟫_ℂ = ⟪(J x : H), u.1⟫_ℂ}
  have hc : IsClosed Z := isClosed_eq (continuous_const.inner continuous_snd)
    (continuous_const.inner continuous_fst)
  have h : (LinearMap.range (D.subtype.prod (D.subtype.comp F)) : Set (H × H)) ⊆ Z := by
    rintro _ ⟨y, rfl⟩
    exact (pair x y).symm
  exact fun y w hy => closure_minimal h hc hy

private theorem even_square {G : Submodule ℂ (H × H)} (hG : IsClosed (G : Set (H × H)))
    {S : Set (H →L[ℂ] H)} (hr : ∀ V ∈ S, ∃ U, Reduces G U V) (t : ℝ) :
    EvenLocal S (regularize G hG t * (regularize G hG t)†) := by
  intro V hv
  obtain ⟨U,h⟩ := hr V hv
  have h' : Reduces G (U†) (V†) := ⟨h.2, by simpa only [adjoint_adjoint] using h.1⟩
  have a := congrArg (fun T : H →L[ℂ] H => T†) (regularize_symmetry hG h' t)
  simp only [adj_mul, adjoint_adjoint] at a
  rw [← mul_assoc, regularize_symmetry hG h t, mul_assoc, ← a, mul_assoc]

/-- Both accuracies use the same positive t. The size of the two graph
norms can depend on the test, energy and vector. -/
private theorem local_approx (pair : ∀ x y : D,
    ⟪(J x : H), (y : H)⟫_ℂ = ⟪(x : H), (F y : H)⟫_ℂ)
    {S : Set (H →L[ℂ] H)} (hr : ∀ V ∈ S, ∃ U, Reduces (graph F) U V)
    (x Ω : D) {a : ℝ} (ha : 0 < a) :
    ∃ A : H →L[ℂ] H, EvenLocal S (A * A†) ∧
      (∀ U V : H →L[ℂ] H, Reduces (graph F) U V → V * A = A * U) ∧
      ‖(F x : H) - A x‖ ≤ a ∧
      ‖(A†) Ω - (J Ω : H)‖ ≤ a := by
  let M := ‖(J (F x) : H)‖ + ‖(F (J Ω) : H)‖ + 1
  have hm : 0 < M := by unfold M; positivity
  let t := a / M
  have ht : 0 < t := div_pos ha hm
  have cap : t * M = a := div_mul_cancel₀ _ hm.ne'
  have hc : IsClosed (graph F : Set (H × H)) := Submodule.isClosed_topologicalClosure _
  refine ⟨regularize (graph F) hc t, even_square hc hr t,
    fun _ _ h => regularize_symmetry hc h t, ?_, ?_⟩
  · rw [norm_sub_rev]
    refine (regularize_bound hc ht (on_graph F x) (on_dual pair (F x))).trans ?_
    exact (mul_le_mul_of_nonneg_left (by unfold M; linarith [norm_nonneg (F (J Ω) : H)] :
      ‖(J (F x) : H)‖ ≤ M) ht.le).trans_eq cap
  · refine (regularize_adjoint_bound hc ht (on_dual pair Ω) (on_graph F (J Ω))).trans ?_
    exact (mul_le_mul_of_nonneg_left (by unfold M; linarith [norm_nonneg (J (F x) : H)] :
      ‖(F (J Ω) : H)‖ ≤ M) ht.le).trans_eq cap
end CommonDomain

end D5

open D5

section Interfaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "Test" => SchwartzMap Momentum ℂ

/-- One regularization family for the entire closed graph. For V=U
the equality is locality. For V=Γ, U=±Γ it is the specified parity. -/
theorem D5.graph_regularization (G : Submodule ℂ (H × H)) (hc : IsClosed (G : Set (H × H))) :
    ∃ A : ℝ → Op, ∀ t : ℝ, 0 < t → ‖A t‖ ≤ t⁻¹ ∧
      (∀ U V : Op, (∀ x y, (x,y) ∈ G → (U x,V y) ∈ G) →
        (∀ x y, (x,y) ∈ G → ((U†) x,(V†) y) ∈ G) → V * A t = A t * U) ∧
      (∀ x y z : H, (x,y) ∈ G → (∀ u v, (u,v) ∈ G → ⟪y,v⟫_ℂ = ⟪z,u⟫_ℂ) →
        ‖A t x - y‖ ≤ t * ‖z‖) ∧
      (∀ Ω v w : H, (∀ u y, (u,y) ∈ G → ⟪Ω,y⟫_ℂ = ⟪v,u⟫_ℂ) → (v,w) ∈ G →
        ‖((A t)†) Ω - v‖ ≤ t * ‖w‖) := by
  exact ⟨regularize G hc, fun t ht => ⟨regularize_norm hc ht,
    fun U V h k => regularize_symmetry hc ⟨h,k⟩ t,
    fun _ _ _ h k => regularize_bound hc ht h k,
    fun _ _ _ h k => regularize_adjoint_bound hc ht h k⟩⟩

variable {R : ℝ → Set (H →L[ℂ] H)} {Loc : ℝ → (H →L[ℂ] H) → Prop}

/-- A single same-parity approximant in the local algebra itself. The
only parity relation is on the common domain. Use σ = 1 for even and
σ = -1 for odd. The commutant operators may move vectors off the core. -/
theorem D5.homogeneous_approximation {D : Submodule ℂ H} (F J γ : Module.End ℂ D)
    (Γ : Op) (σ : ℝ) (hΓ : Γ† = Γ) (core : ∀ x : D, Γ x = (γ x : H))
    (parity : ∀ x : D, γ (F x) = (σ : ℂ) • F (γ x))
    (pair : ∀ x y : D, ⟪(J x : H), (y : H)⟫_ℂ = ⟪(x : H), (F y : H)⟫_ℂ)
    (S : Set (Op))
    (aff : ∀ U ∈ S, ∀ p ∈ closure (Set.range (fun x : D => ((x : H),(F x : H)))),
      (U p.1,U p.2) ∈ closure (Set.range (fun x : D => ((x : H),(F x : H)))) ∧
      ((U†) p.1,(U†) p.2) ∈ closure (Set.range (fun x : D => ((x : H),(F x : H)))))
    (x Ω : D) {a : ℝ} (ha : 0 < a) :
    ∃ A : Op, (∀ V ∈ S, V * A = A * V) ∧ Γ * A = (σ : ℂ) • (A * Γ) ∧
      (∀ V ∈ insert Γ S, V * (A * A†) = (A * A†) * V) ∧
      ‖(F x : H) - A x‖ ≤ a ∧ ‖(A†) Ω - (J Ω : H)‖ ≤ a := by
  let U := (σ : ℂ) • Γ
  have hu : U† = U := by
    unfold U
    rw [map_smulₛₗ, Complex.conj_ofReal, hΓ]
  have hc : IsClosed (graph F : Set (H × H)) := Submodule.isClosed_topologicalClosure _
  have lift : ∀ u v, (u,v) ∈ graph F → (U u,Γ v) ∈ graph F := by
    have h : Set.range (fun y : D => ((y : H),(F y : H))) ⊆
        (fun z : H × H => (U z.1,Γ z.2)) ⁻¹' (graph F : Set (H × H)) := by
      rintro _ ⟨y,rfl⟩
      change ((σ : ℂ) • Γ y,Γ (F y)) ∈ graph F
      rw [core,core,parity]
      simpa only [map_smul, Submodule.coe_smul_of_tower] using
        on_graph F ((σ : ℂ) • γ y)
    have cl := closure_minimal h (hc.preimage ((U.continuous.comp continuous_fst).prodMk
      (Γ.continuous.comp continuous_snd)))
    exact fun u v huv => cl huv
  have hp : Reduces (graph F) U Γ := ⟨lift,by rwa [hu,hΓ]⟩
  have hr : ∀ V ∈ S, Reduces (graph F) V V :=
    fun V hV => ⟨fun y z hyz => (aff V hV (y,z) hyz).1,
      fun y z hyz => (aff V hV (y,z) hyz).2⟩
  have allR : ∀ V ∈ insert Γ S, ∃ B, Reduces (graph F) B V := by
    rintro V (rfl | hV)
    · exact ⟨U,hp⟩
    · exact ⟨V,hr V hV⟩
  obtain ⟨A,hA,hs,hx,hΩ⟩ := local_approx pair allR x Ω ha
  refine ⟨A,fun V hV => hs V V (hr V hV),?_,hA,hx,hΩ⟩
  rw [hs U Γ hp, show U = (σ : ℂ) • Γ from rfl, mul_smul_comm]

/-- The complementary space is exactly the kernel of the positive part.
In particular an atom at s is excluded from the high projection. -/
theorem D5.spectral_split (A : Op) (s : ℝ) :
    ∃ L : Op, L† = L ∧ L * L = L ∧ ‖L‖ ≤ 1 ∧
      (∀ V : Op, V * (A * A†) = (A * A†) * V → V * L = L * V) ∧
      (∀ x : H, L x = 0 ↔ (A * A† - (s : ℂ) • (1 : Op))⁺ x = 0) ∧
      (∀ x : H, s * ‖L x‖ ^ 2 ≤ ‖(A†) (L x)‖ ^ 2) ∧
      (∀ x : H, ‖(A†) (x - L x)‖ ^ 2 ≤ s * ‖x - L x‖ ^ 2) := by
  obtain ⟨hl,hi,hn⟩ := high_projection A s
  refine ⟨high A s,hl,hi,hn,?_,?_,high_energy A s,?_⟩
  · intro V hv
    have h : EvenLocal {V} (A * A†) := by
      intro U hU
      rw [show U = V from hU]
      exact hv
    exact high_local h s V rfl
  · intro x
    rw [high, sub_apply, one_apply, sub_eq_zero]
    change x = low A s x ↔ x ∈ lowSpace A s
    constructor
    · intro he
      rw [he]
      exact proj_mem (low_closed A s) x
    · exact fun hx => (proj_fix (low_closed A s) hx).symm
  · intro x
    rw [high,sub_apply,one_apply,sub_sub_cancel]
    exact shift_low A s (proj_mem (low_closed A s) x)

/-- D6 cutoff interface. R r consists of the commutant tests together
with the parity operator. L is constructed independently of Ω. -/
theorem D5.cutoff (Ω : H) (net : ∀ r B, Loc r B ↔ ∀ V ∈ R r, V * B = B * V) :
    ∀ r : ℝ, 0 < r → ∀ A : Op, Loc r (A * A†) → ∀ s : ℝ, 0 < s →
      ∃ L : Op, Loc r L ∧ L† = L ∧ L * L = L ∧ ‖L‖ ≤ 1 ∧
        ‖L Ω‖ ^ 2 ≤ ‖(A†) Ω‖ ^ 2 / s ∧ ‖(1 - L) * A‖ ≤ √s := by
  intro r _ A ha s hs
  obtain ⟨h1,h2,h3⟩ := high_projection A s
  exact ⟨high A s, (net _ _).mpr (high_local ((net _ _).mp ha) s), h1,h2,h3,
    high_expectation A hs Ω, residual_norm A hs⟩

/-- D6 approximation interface. W is the adjoint column on the vacuum
for the conjugate test. The common-domain hypotheses are needed only
eventually for each fixed compact test. EnergyCut supplies the band domain. -/
theorem D5.approximation {D : Submodule ℂ H} {K : Module.End ℂ D}
    {P : ℝ → Op} (cut : EnergyCut K P) (Ω : D) (b : ℝ)
    (Y : ℝ → Test →ₗ[ℂ] (Op))
    (W : ∀ (η : ℝ) (f : Test), tsupport (⇑f) ⊆ Metric.ball 0 η → ℝ → H)
    (net : ∀ r B, Loc r B ↔ ∀ V ∈ R r, V * B = B * V)
    (smear : ∀ η : ℝ, 0 < η → ∀ (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η),
      ∀ᶠ E in 𝓝[>] (0 : ℝ), ∃ F J : Module.End ℂ D,
        (∀ x y : D, ⟪(J x : H), (y : H)⟫_ℂ = ⟪(x : H), (F y : H)⟫_ℂ) ∧
        (∀ x : H, ∀ y : D, (y : H) = P E x → (F y : H) = Y E f x) ∧
        (J Ω : H) = W η f hf E ∧
        (∀ V ∈ R (b*η/E), ∃ U : Op, ∀ p ∈ closure (Set.range
          (fun x : D => ((x : H), (F x : H)))),
          (U p.1, V p.2) ∈ closure (Set.range (fun x : D => ((x : H), (F x : H)))) ∧
          ((U†) p.1, (V†) p.2) ∈ closure (Set.range (fun x : D => ((x : H), (F x : H)))))) :
    ∀ η : ℝ, 0 < η → ∀ (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η),
      ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ x : H, ∀ a : ℝ, 0 < a → ∃ A : Op,
        Loc (b*η/E) (A * A†) ∧ ‖Y E f x - A (P E x)‖ ≤ a ∧
        ‖(A†) Ω - W η f hf E‖ ≤ a := by
  intro η hη f hf
  filter_upwards [self_mem_nhdsWithin, smear η hη f hf] with E hE h
  change 0 < E at hE
  obtain ⟨F,J,pair,onBand,onVac,locality⟩ := h
  have hr : ∀ V ∈ R (b*η/E), ∃ U, Reduces (graph F) U V := by
    intro V hV
    obtain ⟨U,hu⟩ := locality V hV
    exact ⟨U,fun x y hxy => (hu (x,y) hxy).1, fun x y hxy => (hu (x,y) hxy).2⟩
  intro x a ha
  let y : D := ⟨P E x,cut.domain E hE.le x⟩
  obtain ⟨A,hA,_,hx,hΩ⟩ := local_approx pair hr y Ω ha
  rw [onBand x y rfl] at hx
  rw [onVac] at hΩ
  exact ⟨A,(net _ _).mpr hA,hx,hΩ⟩

/-- Physical-radius version for D6.physical_approximation. Graph
affiliation is used at the enlarged radius, before any energy scaling. -/
theorem D5.physical_graph {D : Submodule ℂ H} (Ω : D) (b : ℝ)
    (F J : Test → Module.End ℂ D)
    (net : ∀ r B, Loc r B ↔ ∀ V ∈ R r, V * B = B * V)
    (pair : ∀ g : Test, HasCompactSupport (⇑g) → ∀ x y : D,
      ⟪(J g x : H), (y : H)⟫_ℂ = ⟪(x : H), (F g y : H)⟫_ℂ)
    (aff : ∀ ρ : ℝ, 0 < ρ → ∀ g : Test, tsupport (⇑g) ⊆ Metric.ball 0 ρ →
      ∀ V ∈ R (b*ρ), ∃ U : Op, ∀ p ∈ closure (Set.range (fun x : D => ((x : H), (F g x : H)))),
        (U p.1, V p.2) ∈ closure (Set.range (fun x : D => ((x : H), (F g x : H)))) ∧
        ((U†) p.1, (V†) p.2) ∈ closure (Set.range (fun x : D => ((x : H), (F g x : H))))) :
    ∀ ρ : ℝ, 0 < ρ → ∀ g : Test, tsupport (⇑g) ⊆ Metric.ball 0 ρ →
      ∀ y : D, ∀ a : ℝ, 0 < a → ∃ A : Op, Loc (b*ρ) (A * A†) ∧
        ‖(F g y : H) - A y‖ ≤ a ∧ ‖(A†) Ω - (J g Ω : H)‖ ≤ a := by
  intro ρ hρ g hg y a ha
  have hc : HasCompactSupport (⇑g) := (isCompact_closedBall (0 : Momentum) ρ).of_isClosed_subset
    (isClosed_tsupport _) (hg.trans Metric.ball_subset_closedBall)
  have hr : ∀ V ∈ R (b*ρ), ∃ U, Reduces (graph (F g)) U V := by
    intro V hV
    obtain ⟨U,hu⟩ := aff ρ hρ g hg V hV
    exact ⟨U,fun x z hx => (hu (x,z) hx).1,fun x z hx => (hu (x,z) hx).2⟩
  obtain ⟨A,hA,_,hx,hΩ⟩ := local_approx (pair g hc) hr y Ω ha
  exact ⟨A,(net _ _).mpr hA,hx,hΩ⟩

/-- The three estimates at the same open spectral threshold, with the
middle term obtained from the D3 measurement on the actual projection. -/
theorem D5.measured_cutoff {P A : Op} {Ω : H} {d s : ℝ} {S : Set (Op)}
    (hp : P† = P) (hc : ‖P‖ ≤ 1)
    (measure : ∀ L : Op, (∀ V ∈ S, V * L = L * V) → L† = L → L * L = L → ‖L‖ ≤ 1 →
      ‖P * (L - ⟪Ω, L Ω⟫_ℂ • (1 : Op)) * P‖ ≤ d)
    (ha : ∀ V ∈ S, V * (A * A†) = (A * A†) * V) (hs : 0 < s) :
    ∃ L : Op, (∀ V ∈ S, V * L = L * V) ∧ L† = L ∧ L * L = L ∧ ‖L‖ ≤ 1 ∧
      ‖L Ω‖ ^ 2 ≤ ‖(A†) Ω‖ ^ 2 / s ∧
      ‖P * L‖ ^ 2 ≤ d + ‖(A†) Ω‖ ^ 2 / s ∧ ‖(1 - L) * A‖ ≤ √s := by
  obtain ⟨h1,h2,h3⟩ := high_projection A s
  exact ⟨high A s, high_local (A := A) (S := S) ha s, h1,h2,h3,
    high_expectation A hs Ω,
    high_compression (A := A) (S := S) (Ω := Ω) (d := d) hp hc measure ha hs,
    residual_norm A hs⟩

end Interfaces

section Separation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Fixed-threshold column estimate for a compact smear Y = T P and
w = T* Ω. Only pointwise joint approximation is used. The accuracy is
sent to zero before taking the operator norm. -/
theorem D5.column_bound {P Y : Op} {Ω w : H} {d s : ℝ} {S : Set (Op)}
    (hp : P† = P) (hc : ‖P‖ ≤ 1)
    (measure : ∀ L : Op, (∀ V ∈ S, V * L = L * V) → L† = L → L * L = L → ‖L‖ ≤ 1 →
      ‖P * (L - ⟪Ω, L Ω⟫_ℂ • (1 : Op)) * P‖ ≤ d)
    (approx : ∀ x : H, ∀ a : ℝ, 0 < a → ∃ A : Op,
      (∀ V ∈ S, V * (A * A†) = (A * A†) * V) ∧
      ‖Y x - A (P x)‖ ≤ a ∧ ‖(A†) Ω - w‖ ≤ a)
    (hs : 0 < s) :
    ‖P * Y‖ ≤ √(d + ‖w‖ ^ 2 / s) * ‖Y‖ + √s := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  let b (a : ℝ) := a + (√(d + (‖w‖ + a) ^ 2 / s) * (‖Y x‖ + a) + √s * ‖x‖)
  have cb : Continuous b := by unfold b; fun_prop
  have hi : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (b 0)) := cb.continuousWithinAt
  have h : ‖P (Y x)‖ ≤ b 0 := by
    apply ge_of_tendsto hi
    filter_upwards [self_mem_nhdsWithin] with a ha
    change 0 < a at ha
    obtain ⟨A,hA,hy,hw⟩ := approx x a ha
    have hy' : ‖A (P x)‖ ≤ ‖Y x‖ + a := by
      rw [norm_sub_rev] at hy
      linarith only [hy, norm_sub_norm_le (A (P x)) (Y x)]
    have hw' : ‖(A†) Ω‖ ≤ ‖w‖ + a := by
      linarith only [hw, norm_sub_norm_le ((A†) Ω) w]
    have hmove : ‖P (Y x)‖ ≤ a + ‖P (A (P x))‖ := by
      apply sub_le_iff_le_add.mp
      refine (norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]
      exact (P.le_of_opNorm_le hc _).trans (by rwa [one_mul])
    refine hmove.trans (add_le_add le_rfl ((split_bound hp hc (S := S) (Ω := Ω) (d := d)
      measure (A := A) hA hs (P x)).trans (add_le_add ?_ ?_)))
    · exact mul_le_mul (Real.sqrt_le_sqrt (add_le_add le_rfl (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hw' 2) hs.le))) hy' (norm_nonneg _) (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using P.le_of_opNorm_le hc x)
        (Real.sqrt_nonneg _)
  simp only [b, add_zero, zero_add] at h
  rw [add_mul, mul_assoc, mul_apply]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (Y.le_opNorm x) (Real.sqrt_nonneg _)) le_rfl)

/-- Uniform separation for an arbitrary index filter. For every sufficiently
small radius η, D4 supplies one short column Y and its adjoint-vacuum vector
w at the requested accuracy. The cost M is fixed before η is chosen.
Neither the region, the units nor the commutant need be fixed along l. -/
theorem D5.uniform_separation {ι : Type*} {l : Filter ι}
    {P X : ι → Op} {Ω : ι → H} {C M : ℝ}
    (band : ∀ᶠ i in l, (P i)† = P i ∧ ‖P i‖ ≤ 1)
    (short : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ (Y : ι → Op) (w : ι → H), Tendsto w l (𝓝 0) ∧
      ∀ᶠ i in l, ‖X i - P i * Y i‖ ≤ ε ∧ ‖Y i‖ ≤ M + ε ∧
        ∃ S : Set (Op),
          (∀ L : Op, (∀ V ∈ S, V * L = L * V) → L† = L → L * L = L → ‖L‖ ≤ 1 →
            ‖P i * (L - ⟪Ω i, L (Ω i)⟫_ℂ • (1 : Op)) * P i‖ ≤ C * η) ∧
          (∀ x : H, ∀ a : ℝ, 0 < a → ∃ A : Op,
            (∀ V ∈ S, V * (A * A†) = (A * A†) * V) ∧
            ‖Y i x - A (P i x)‖ ≤ a ∧ ‖(A†) (Ω i) - w i‖ ≤ a)) :
    Tendsto X l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let b (r : ℝ) := r + (√(C * r) * (M + r) + √r)
  have cb : Continuous b := by unfold b; fun_prop
  have ez : b 0 < δ := by simpa [b] using hδ
  have lim : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (b 0)) := cb.continuousWithinAt
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,small,hshort⟩ :=
    (pos.and ((lim.eventually (gt_mem_nhds ez)).and short)).exists
  change b r < δ at small
  obtain ⟨Y,w,hw,hy⟩ := hshort r hr
  let g (v : H) := r + (√(C * r + ‖v‖ ^ 2 / r) * (M + r) + √r)
  have cg : Continuous g := by unfold g; fun_prop
  have g0 : g 0 < δ := by simpa only [g, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div, add_zero] using small
  filter_upwards [band, hy, (cg.continuousAt.tendsto.comp hw).eventually
    (gt_mem_nhds g0)] with i hP hY hi
  rw [dist_zero_right]
  obtain ⟨hx,hM,S,measure,approx⟩ := hY
  have h := D5.column_bound (S := S) (Y := Y i) (w := w i) (Ω := Ω i) hP.1 hP.2
    measure approx hr
  have h' := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hx)
  refine lt_of_le_of_lt (h'.trans (add_le_add le_rfl (h.trans
    (add_le_add (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)) le_rfl)))) hi

end Separation

section Composition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "Test" => SchwartzMap Momentum ℂ
local notation "rightZero" => 𝓝[>] (0 : ℝ)

/-- Fixed physical Hilbert space, variable energy units H/E. The only
analytic inputs beyond the realization of the smears are the D3 estimate,
the D4 short-test bounds and adjoint-vacuum decay for the chosen test.
The conclusion applies to a transfer plateau g without a bound on any
seminorm of the short tests. -/
theorem D5.separation_from_graphs {D : Submodule ℂ H} {K : Module.End ℂ D}
    {P : ℝ → Op} (cut : EnergyCut K P) (Ω : D) {b C M : ℝ} (hb : 0 < b)
    (R : ℝ → Set (Op)) (Y : ℝ → Test →ₗ[ℂ] (Op)) (g : Test)
    (W : ∀ (η : ℝ) (f : Test), tsupport (⇑f) ⊆ Metric.ball 0 η → ℝ → H)
    (measure : ∀ᶠ E in rightZero, ∀ r : ℝ, 0 < r → E*r ≤ 1 →
      ∀ L : Op, (∀ V ∈ R r, V * L = L * V) → L† = L → L * L = L → ‖L‖ ≤ 1 →
        ‖P E * (L - ⟪(Ω : H), L Ω⟫_ℂ • (1 : Op)) * P E‖ ≤ C * (E*r))
    (short : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η),
        Tendsto (W η f hf) rightZero (𝓝 0) ∧
        ∀ᶠ E in rightZero, ‖Y E g - Y E f‖ ≤ ε ∧ ‖Y E f‖ ≤ M + ε)
    (smear : ∀ η : ℝ, 0 < η → ∀ (f : Test) (hf : tsupport (⇑f) ⊆ Metric.ball 0 η),
      ∀ᶠ E in rightZero, ∃ F J : Module.End ℂ D,
        (∀ x y : D, ⟪(J x : H), (y : H)⟫_ℂ = ⟪(x : H), (F y : H)⟫_ℂ) ∧
        (∀ x : H, ∀ y : D, (y : H) = P E x → (F y : H) = Y E f x) ∧
        (J Ω : H) = W η f hf E ∧
        (∀ V ∈ R (b*η/E), ∃ U : Op, ∀ p ∈ closure (Set.range
          (fun x : D => ((x : H), (F x : H)))),
          (U p.1, V p.2) ∈ closure (Set.range (fun x : D => ((x : H), (F x : H)))) ∧
          ((U†) p.1, (V†) p.2) ∈ closure (Set.range (fun x : D => ((x : H), (F x : H)))))) :
    Tendsto (fun E => P E * Y E g) rightZero (𝓝 0) := by
  let Loc := fun r (B : Op) => ∀ V ∈ R r, V * B = B * V
  have ap := D5.approximation cut Ω b Y W (R := R) (Loc := Loc) (fun _ _ => Iff.rfl) smear
  refine D5.uniform_separation (P := P) (Ω := fun _ => (Ω : H)) (C := C*b) (M := M) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E hE
    change 0 < E at hE
    refine ⟨?_, cut.contract E hE.le⟩
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [adjoint_inner_right, cut.hermitian E hE.le]
  · have diam : ∀ᶠ η in rightZero, η < 1 / b :=
      (show Tendsto (fun t : ℝ => t) rightZero (𝓝 0) from nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by positivity : 0 < 1 / b))
    filter_upwards [self_mem_nhdsWithin,diam] with η hη hη'
    change 0 < η at hη
    intro ε hε
    obtain ⟨f,hf,hvac,hY⟩ := short η hη ε hε
    refine ⟨fun E => Y E f, W η f hf, hvac, ?_⟩
    filter_upwards [self_mem_nhdsWithin,hY,measure,ap η hη f hf] with E hE he hm ha
    change 0 < E at hE
    have rad : E * (b*η/E) = b*η := mul_div_cancel₀ _ hE.ne'
    have hrad : E * (b*η/E) ≤ 1 := by
      rw [rad, mul_comm]
      exact (lt_div_iff₀ hb).mp hη' |>.le
    refine ⟨?_,he.2,R (b*η/E),?_,ha⟩
    · rw [← mul_sub]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (cut.contract E hE.le)).trans he.1)
    · intro L hL sl il nl
      have h := hm (b*η/E) (by positivity) hrad L hL sl il nl
      rwa [rad, ← mul_assoc] at h
end Composition

#print axioms XuGap.D5.graph_regularization
#print axioms XuGap.D5.homogeneous_approximation
#print axioms XuGap.D5.spectral_split
#print axioms XuGap.D5.cutoff
#print axioms XuGap.D5.approximation
#print axioms XuGap.D5.physical_graph
#print axioms XuGap.D5.measured_cutoff
#print axioms XuGap.D5.column_bound
#print axioms XuGap.D5.uniform_separation
#print axioms XuGap.D5.separation_from_graphs
end XuGap
