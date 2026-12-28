import XuGap.CenteredLocal
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (T:VacuumTranslations H)
theorem actualFarApprox_excludes (A:Momentum→ℂ) (v w:H)
    (h0:⟪T.vac,v⟫_ℂ=0)
    (h:∀ x:Momentum,Tendsto (fun n:ℕ=>A (spaceRay n+x)-⟪w,T.U (spaceRay n+x) v⟫_ℂ) atTop (𝓝 0)):
    ExcludesConstant A:=by
  intro z M hM
  apply le_of_forall_pos_le_add
  intro ε he
  apply T.far_constant (w:=w) h0 spaceRay
  intro x
  have hε:∀ᶠ n in atTop,‖A (spaceRay n+x)-⟪w,T.U (spaceRay n+x) v⟫_ℂ‖≤ε:=by
    exact ((h x).norm).eventually (by simpa using (eventually_le_nhds he))
  filter_upwards [hε] with n hn
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A (spaceRay n+x)) _).trans
    (by rw [norm_sub_rev ⟪w,T.U (spaceRay n+x) v⟫_ℂ];linarith [hM (spaceRay n+x)])

variable {A:Momentum→ℂ} (a:RegularBand A) (v w:H)
 (h0:⟪T.vac,v⟫_ℂ=0)
 (hFar:∀ x:Momentum,∀ᶠ n:ℕ in atTop,A (spaceRay n+x)=⟪w,T.U (spaceRay n+x) v⟫_ℂ)
 (hU:∀ y:H,Continuous (fun x:Momentum=>T.U x y))
include T a v w h0 hFar hU in
theorem actualFarSmear_excludes (g:𝓢(Momentum,ℂ)) (τ:ℝ):
    ExcludesConstant (spaceSmear g A τ):=by
  let ψ:=∫ y:Momentum,g y • T.U (shellShift τ y) v
  have hψ:Integrable (fun y:Momentum=>g y • T.U (shellShift τ y) v):=by
    refine (g.integrable.norm.mul_const ‖v‖).mono' ?_ ?_
    · exact (g.continuous.smul ((hU v).comp (shellShift_cont τ))).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_smul,T.isometry]
  have hψ0:⟪T.vac,ψ⟫_ℂ=0:=by
    rw [show ⟪T.vac,ψ⟫_ℂ=(innerSL ℂ T.vac) ψ by rfl,←(innerSL ℂ T.vac).integral_comp_comm hψ]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    rw [map_smul]
    change g y • ⟪T.vac,T.U (shellShift τ y) v⟫_ℂ=0
    rw [T.invariant,h0,smul_zero]
  apply actualFarApprox_excludes T _ ψ w hψ0
  intro x
  let L (n:ℕ):H→L[ℂ] ℂ:=(innerSL ℂ w).comp (T.U (spaceRay n+x))
  have he (n:ℕ):⟪w,T.U (spaceRay n+x) ψ⟫_ℂ=
      ∫ y:Momentum,g y * ⟪w,T.U (spaceRay n+x+shellShift τ y) v⟫_ℂ:=by
    change L n ψ=_
    rw [←(L n).integral_comp_comm hψ]
    apply integral_congr_ae
    filter_upwards with y
    rw [map_smul,smul_eq_mul]
    change g y * ⟪w,T.U (spaceRay n+x) (T.U (shellShift τ y) v)⟫_ℂ=_
    rw [T.mul]
  obtain ⟨M,hM⟩:=a.bdd
  have hm:0≤M:=(norm_nonneg (A 0)).trans (hM 0)
  let P (n:ℕ) (y:Momentum):=g y*(A (spaceRay n+x+shellShift τ y)-⟪w,T.U (spaceRay n+x+shellShift τ y) v⟫_ℂ)
  have hInt (n:ℕ):Integrable (fun y:Momentum=>g y*⟪w,T.U (spaceRay n+x+shellShift τ y) v⟫_ℂ):=by
    refine (g.integrable.norm.mul_const (‖w‖*‖v‖)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      exact g.continuous.mul ((innerSL ℂ w).continuous.comp ((hU v).comp
        (continuous_const.add (shellShift_cont τ))))
    · filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by rw [T.isometry])) (norm_nonneg _)
  have hEq (n:ℕ):spaceSmear g A τ (spaceRay n+x)-⟪w,T.U (spaceRay n+x) ψ⟫_ℂ=∫ y,P n y:=by
    rw [he]
    unfold spaceSmear P
    rw [←integral_sub (spaceSmear_int a τ g _) (hInt n)]
    simp_rw [mul_sub]
  simp_rw [hEq]
  have hlim:Tendsto (fun n:ℕ=>∫ y,P n y) atTop (𝓝 (∫ y:Momentum,(0:ℂ))):=by
    apply tendsto_integral_of_dominated_convergence (fun y:Momentum=>‖g y‖*(M+‖w‖*‖v‖))
    · intro n
      exact (g.continuous.mul ((a.cont.comp (continuous_const.add (shellShift_cont τ))).sub
        ((innerSL ℂ w).continuous.comp ((hU v).comp (continuous_const.add (shellShift_cont τ)))))).aestronglyMeasurable
    · exact g.integrable.norm.mul_const _
    · intro n
      filter_upwards with y
      unfold P
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hM _) ((norm_inner_le_norm _ _).trans_eq (by rw [T.isometry])))) (norm_nonneg _)
    · filter_upwards with y
      apply tendsto_const_nhds.congr'
      filter_upwards [hFar (x+shellShift τ y)] with n hn
      unfold P
      rw [add_assoc,hn,sub_self,mul_zero]
  simpa using hlim

#print axioms XuGap.actualFarApprox_excludes
#print axioms XuGap.actualFarSmear_excludes
end XuGap
