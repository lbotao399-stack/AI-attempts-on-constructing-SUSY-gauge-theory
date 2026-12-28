import XuGap.ActualAveragePositive
import XuGap.ActualSmoothedOperator
import XuGap.ActualFieldGraphEffect
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
theorem actualAverage_stationary (r : ℝ) (A : H →L[ℂ] H) (f : TimeTest)
    (hm : (∫ t, f t)=1) (x : H) (h : ∀ y, S.move y x=x) :
    ⟪x,S.average r A f x⟫_ℂ = ⟪x,A x⟫_ℂ := by
  rw [S.average_inner]
  simp_rw [JointSpectrum.timeOrbit,S.transport_inner,h]
  rw [integral_mul_const,hm,one_mul]

theorem actualLocalEffect_approx (r : ℝ) (hr : 0 < r) (ε R : ℝ) (he : 0 < ε) (hR : 0 < R)
    (F G : Module.End ℂ S.resolution.smooth)
    (h : ∀ u v : S.resolution.smooth, ⟪(F u:H),(v:H)⟫_ℂ = ⟪(u:H),(G v:H)⟫_ℂ)
    (x : S.resolution.smooth) :
    ∃ (t : ℝ) (b : ContDiffBump (0:ℝ)), 0 < t ∧ b.rOut ≤ R ∧
      let E := (actualFieldGraph S.resolution.smooth F G S.resolution.dense h).effect t
      let A := S.average r E (timeBump b)
      ‖A‖ ≤ 1 ∧ (∀ y : H, 0 ≤ (⟪y,A y⟫_ℂ).re) ∧
      (∀ y z : H, ⟪A y,z⟫_ℂ=⟪y,A z⟫_ℂ) ∧
      ‖(F x:H)-A (F x:H)‖ ≤ ε ∧
      SmoothContraction (actualN S) (actualSmoothedOperator S r E (timeBump b) hr) ∧
      (∀ y : S.resolution.smooth, (∀ z, S.move z (y:H)=y) →
        (⟪(y:H),A y⟫_ℂ).re ≤ (‖G y‖/t)^2) := by
  let Q := actualFieldGraph S.resolution.smooth F G S.resolution.dense h
  let t := ε/(2*(1+‖x‖))
  have ht : 0 < t := by unfold t; positivity
  have htx : t*‖x‖ ≤ ε/2 := by
    dsimp [t]
    have hx : 0 ≤ ‖x‖ := norm_nonneg _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+‖(x:H)‖))).2
    nlinarith
  obtain ⟨b,hb,hclose⟩ := actualAverage_bump_approx S r (Q.effect t) (ε/2) R
    (by positivity) hR (F x)
  let A := S.average r (Q.effect t) (timeBump b)
  have hn : ‖A‖ ≤ 1 := by
    refine (S.average_bound r _ _).trans ?_
    have hn' : (∫ q, ‖timeBump b q‖)=1 := (bumpSeed b hb).norm
    rw [hn',one_mul]
    exact Q.effect_contract t
  have hp (y : H) : 0 ≤ (⟪y,A y⟫_ℂ).re := by
    apply actualAverage_positive S r (Q.effect t) (timeBump b)
    · intro z
      rw [Q.effect_pair]
      positivity
    · intro q
      change 0 ≤ ((b.normed volume q:ℝ):ℂ).re ∧ ((b.normed volume q:ℝ):ℂ).im=0
      exact ⟨b.nonneg_normed _,rfl⟩
  have hsym : ContinuousLinearMap.adjoint (Q.effect t)=Q.effect t := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right,Q.effect_symm]
  have herr := Q.cut_error ht (actualFieldGraph_rel S.resolution.smooth F G S.resolution.dense h x)
  refine ⟨t,b,ht,hb,hn,hp,S.average_hermitian r _ _ hsym (bumpSeed b hb).real,?_,
    actualSmoothedOperator_contraction S r _ _ hr,?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub (F x:H) (Q.effect t (F x)) (A (F x))).trans
      ((add_le_add (herr.trans htx) (show ‖Q.effect t (F x:H)-A (F x:H)‖ ≤ ε/2 from by
        rw [norm_sub_rev]; exact hclose)).trans_eq (by ring))
  · intro y hy
    change (⟪(y:H),A y⟫_ℂ).re ≤ _
    have hm : (∫ q, timeBump b q)=1 := (bumpSeed b hb).mass
    unfold A
    rw [actualAverage_stationary S r _ _ hm y hy]
    exact Q.vacuum_cut ht (actualFieldGraph_dual S.resolution.smooth F G S.resolution.dense h y)

#print axioms XuGap.actualAverage_stationary
#print axioms XuGap.actualLocalEffect_approx
end XuGap
