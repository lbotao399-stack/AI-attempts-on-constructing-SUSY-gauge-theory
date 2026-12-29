import MovingGraph

/-! Identify the closed relation with the actual rational action and its
fallback. Use the original observation map in the graph witness. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open LinearMap
variable {m : ℕ} (B : Fine n →ₗ[ℂ] Fine m) (h : ℝ)

omit [NeZero n] in
theorem output_witness (x : Fine n) (hx : invisible B x = 0) :
    ∃ w : Fine m, ∀ v, ⟪v,x⟫_ℂ = ⟪B v,w⟫_ℂ := by
  obtain ⟨y,hy,_⟩ := normalized_lift B x hx
  let R := (gramBasis B).repr.symm.toLinearEquiv.toLinearMap.comp
    (rows (gramBasis B) (fun i => (Real.sqrt (gramEnergy B i))⁻¹))
  have he : normalized B = R.comp B := rfl
  rw [he,adjoint_comp,comp_apply] at hy
  exact ⟨adjoint R y,fun v => by rw [← hy,adjoint_inner_right]⟩

theorem multiplier_identity (hh : 0 < h) (x : Fine n) :
    adjoint (dirac U) (dirac U (x-action U h x)) =
      ((h^2 : ℝ) : ℂ) • action U h x := by
  apply (basis U).repr.injective
  apply PiLp.ext
  intro i
  have he : 0 ≤ energy U i := energy_eigen_nonnegative U i
  have hs : energy U i * (1-factor h (energy U i)) =
      h^2 * factor h (energy U i) := by
    unfold factor
    have hp : 0 < energy U i+h^2 := by positivity
    field_simp
    ring
  have hc := congrArg Complex.ofReal hs
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one] at hc
  rw [OrthonormalBasis.repr_apply_apply,adjoint_inner_right,← adjoint_inner_left,
    native_eigen,inner_smul_left,Complex.conj_ofReal,
    ← OrthonormalBasis.repr_apply_apply,map_sub,PiLp.sub_apply,map_smul,
    PiLp.smul_apply,action_coord,smul_eq_mul]
  linear_combination (norm := ring) (basis U).repr x i * hc

theorem solve_graph (hh : 0 < h) (L : Fine n →ₗ[ℂ] Fine n)
    (x : Fine n) (hB : B (L x) = 0)
    (he : invisible B (action U h (L x)) = invisible B x) :
    ∃ z w, Relation h ((dirac U |>.toContinuousLinearMap,B.toContinuousLinearMap),x)
      (x-action U h (L x),z,w) := by
  obtain ⟨w,hw⟩ := output_witness B (x-action U h (L x)) (by rw [map_sub,he,sub_self])
  refine ⟨L x,w,hB,hw,fun v => ?_⟩
  change ⟪dirac U v, dirac U (L x-(x-(x-action U h (L x))))⟫_ℂ =
    ((h^2:ℝ):ℂ) * ⟪v,x-(x-action U h (L x))⟫_ℂ
  rw [sub_sub_cancel,← adjoint_inner_right,multiplier_identity U h hh,inner_smul_right]

omit [NeZero n] in
theorem fallback_graph (x : Fine n) :
    ∃ z w, Relation h ((ContinuousLinearMap.id ℂ (Fine n),B.toContinuousLinearMap),x)
      (x-invisible B x,z,w) := by
  obtain ⟨w,hw⟩ := output_witness B (x-invisible B x)
    (by rw [map_sub,invis_fix B _ (invis_zero B _),sub_self])
  let z := invisible B x + ((h^2:ℝ):ℂ) • invisible B x
  have hz : B z = 0 := by
    unfold z
    rw [map_add,map_smul,invis_zero,smul_zero,add_zero]
  refine ⟨z,w,hz,hw,fun v => ?_⟩
  dsimp only [z,ContinuousLinearMap.id_apply]
  rw [sub_sub_cancel,add_sub_cancel_left,inner_smul_right]

#print axioms XuGap.MovingObserver.output_witness
#print axioms XuGap.MovingObserver.multiplier_identity
#print axioms XuGap.MovingObserver.solve_graph
#print axioms XuGap.MovingObserver.fallback_graph

end XuGap.MovingObserver
