import EightRead
import TrialDelay

/-!
# The exact zero-perturbation word as a linear operator on the original samples
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 560000
set_option maxRecDepth 4000

open Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Site Op)
variable {n k : ℕ} [NeZero n] {M : Op n} {B η : ℝ}

theorem word_linear (e : Even n) (k : ℕ) :
    ∃ T : Fields n →ₗ[ℂ] Fields n, ∀ u, T u = word k (seam (reference 0 n)) (asSite u) := by
  obtain ⟨t,b⟩ := e
  haveI : NeZero t := ⟨by intro f; have := NeZero.ne n; omega⟩
  have h : n=1*n := (one_mul _).symm
  have g : n=2*t := by omega
  let T := (fullWord (oriented false (boxSteps h g)) k).prodMap
    ((fullWord (oriented true (boxSteps h g)) k).prodMap (fullWord (flatSteps n) k))
  let R := splitColors n
  refine ⟨R.toLinearMap.comp (T.comp R.symm.toLinearMap),?_⟩
  intro u
  obtain ⟨⟨v,w,z⟩,rfl⟩ := R.surjective u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,R.symm_apply_apply]
  exact (word_palette (upper_match h g) (lower_match h g) (neutral_match n) k v w z).symm

omit [NeZero n] in
/-- This is a coordinate identity for arbitrary linear operators. It makes
no projector or Hermiticity assertion for the auxiliary matrix. -/
theorem matrix_realization (T : Fields n →ₗ[ℂ] Fields n) :
    ∃ M : Op n, ∀ u, bandDirac M u = T u := by
  let G := (physicalPlus n).reflection
  let W := G.symm.toLinearEquiv.toLinearMap.comp T + (LinearMap.id - plusProjection n)
  let Z := (flatten n).toLinearMap.comp (W.comp (flatten n).symm.toLinearMap)
  let M := LinearMap.toMatrix' Z
  have a (u : Fields n) : onFields M u = W u := by
    apply (flatten n).injective
    rw [flatten_onFields,←Matrix.toLin'_apply]
    unfold M
    rw [Matrix.toLin'_toMatrix']
    change flatten n (W ((flatten n).symm (flatten n u))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨M,?_⟩
  intro u
  rw [band_action,a]
  change G (G.symm (T u) + (u - plusProjection n u) - (u - plusProjection n u)) = _
  rw [add_sub_cancel_right,G.apply_symm_apply]

theorem word_trials {δ : ℝ} (hd : 0 < δ)
    (late : delay 0 δ < n) (e : Even n) (k : ℕ) :
    finrank ℂ (trialPlus n) = 6 ∧ finrank ℂ (trialMinus n) = 2 ∧
    ∃ η : ℝ, 0 ≤ η ∧ 2*η < δ/(6*(n:ℝ)) ∧
      (∀ u ∈ trialPlus n, ‖word k (seam (reference 0 n)) (asSite u)‖ ≤ η*‖u‖) ∧
      (∀ u ∈ trialMinus n, ‖word k (seam (reference 0 n)) (asSite u)‖ ≤ η*‖u‖) := by
  obtain ⟨T,b⟩ := word_linear e k
  obtain ⟨M,c⟩ := matrix_realization T
  have t : transported M k |0| := by intro u; simp [c,b]
  obtain ⟨six,two,η,hη,_,sep,lp,lm⟩ := settled_trials hd late t
  refine ⟨six,two,η,hη,sep,?_,?_⟩
  · intro u hu
    rw [←b,←c,band_plus _ _ (trial_plus _ hu)]
    exact lp u hu
  · intro u hu
    rw [←b,←c,band_minus _ _ (trial_minus _ hu)]
    exact lm u hu

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.word_linear
#print axioms XuGap.MagneticGrid.matrix_realization
#print axioms XuGap.MagneticGrid.word_trials
