import MovingPolar

/-! Solve the compressed equation on the true kernel of B. The operator
whose lower bound is used is the compression of A, independent of
how close the nonzero output Gram eigenvalues are to zero. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open LinearMap
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  (B : X →ₗ[ℂ] Y)

def kernelPart : X →ₗ[ℂ] ker B :=
  (invisible B).codRestrict (ker B) (fun x => mem_ker.mpr (invis_zero B x))

variable (A : X →ₗ[ℂ] X)

def compressed := (kernelPart B).comp (A.comp (ker B).subtype)

theorem coercive_norm
    (ha : ∀ z, B z = 0 → ‖z‖^2 / 4 ≤ RCLike.re ⟪z,A z⟫_ℂ)
    (z : X) (hz : B z = 0) :
    ‖z‖ ≤ 4 * ‖invisible B (A z)‖ := by
  have h := ha z hz
  rw [← invis_inner B _ _ hz] at h
  have e := h.trans (re_inner_le_norm _ _)
  rcases (norm_nonneg z).eq_or_lt with he|he
  · rw [← he]; positivity
  · apply le_of_mul_le_mul_left _ he
    linarith only [e]

theorem kernel_bijective
    (ha : ∀ z, B z = 0 → ‖z‖^2 / 4 ≤ RCLike.re ⟪z,A z⟫_ℂ) :
    Function.Bijective (compressed B A) := by
  suffices h : Function.Injective (compressed B A) from ⟨h,surjective_of_injective h⟩
  intro x y h
  have he : invisible B (A (↑x-↑y)) = 0 := by
    rw [map_sub,map_sub,sub_eq_zero]
    exact congrArg (fun v : ker B => (v:X)) h
  have hh := coercive_norm B A ha (↑x-↑y) (by
    rw [map_sub,mem_ker.mp x.property,mem_ker.mp y.property,sub_self])
  rw [he,norm_zero,mul_zero] at hh
  exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hh))

theorem bounded_solution
    (ha : ∀ z, B z = 0 → ‖z‖^2 / 4 ≤ RCLike.re ⟪z,A z⟫_ℂ) :
    ∃ L : X →ₗ[ℂ] X, ∀ x,
      B (L x) = 0 ∧ invisible B (A (L x)) = invisible B x ∧
      ‖L x‖ ≤ 4 * ‖x‖ ∧ (invisible B x = 0 → L x = 0) := by
  let e := LinearEquiv.ofBijective (compressed B A) (kernel_bijective B A ha)
  let L := (ker B).subtype.comp (e.symm.toLinearMap.comp (kernelPart B))
  refine ⟨L,fun x => ?_⟩
  have h0 : B (L x) = 0 := mem_ker.mp (e.symm (kernelPart B x)).property
  have he : invisible B (A (L x)) = invisible B x :=
    congrArg (fun v : ker B => (v:X)) (e.apply_symm_apply (kernelPart B x))
  have h := coercive_norm B A ha (L x) h0
  rw [he] at h
  refine ⟨h0,he,h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)),fun ht => ?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [split_norm B x,sq_nonneg ‖normalized B x‖]
  · rw [ht,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h

theorem common_reading
    (ha : ∀ z, B z = 0 → ‖z‖^2 / 4 ≤ RCLike.re ⟪z,A z⟫_ℂ)
    (hc : ∀ z, ‖A z‖ ≤ ‖z‖) :
    ∃ L : X →ₗ[ℂ] X, ∀ x,
      B (L x) = 0 ∧ ‖L x‖ ≤ 4*‖x‖ ∧
      (invisible B x = 0 → x - A (L x) = x) ∧
      ∃ y : Y, adjoint (normalized B) y = x - A (L x) ∧
        ‖y‖ = ‖x - A (L x)‖ ∧ ‖y‖ ≤ 5*‖x‖ := by
  obtain ⟨L,hL⟩ := bounded_solution B A ha
  refine ⟨L,fun x => ?_⟩
  obtain ⟨h0,he,h,hf⟩ := hL x
  obtain ⟨y,hy,hn⟩ := normalized_lift B (x - A (L x)) (by rw [map_sub,he,sub_self])
  refine ⟨h0,h,fun ht => by rw [hf ht,map_zero,sub_zero],y,hy,hn,?_⟩
  rw [hn]
  linarith only [norm_sub_le x (A (L x)),hc (L x),h]

#print axioms XuGap.MovingObserver.coercive_norm
#print axioms XuGap.MovingObserver.kernel_bijective
#print axioms XuGap.MovingObserver.bounded_solution
#print axioms XuGap.MovingObserver.common_reading

end XuGap.MovingObserver
