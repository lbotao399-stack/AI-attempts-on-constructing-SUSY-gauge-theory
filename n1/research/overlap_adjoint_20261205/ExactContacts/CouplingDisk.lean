import ExactContacts.ComplexWeight

/-!
# A common complex coupling disk for the physical A and P partition functions
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb

theorem centered_difference (b : Geometry) (P : Bool) (g : 0 ≤ β)
    {r : ℝ} (p : 0 ≤ r) (u : r ≤ 1/2)
    {z : ℂ} (h : ‖z‖ ≤ r*β/(2*(b.n:ℝ)^4)) :
    ‖Complex.exp (-z*(6*(b.n:ℂ)^4)) * partition P b.n (β+z) - (mass P b.n β : ℂ)‖ ≤
      4*r*(∫ U, Real.exp (perSite P β U) * weight P β U ∂linkMeasure b.n) := by
  let F := fun U : Config b.n => Complex.exp (-z*(deficit P U : ℂ))
  have a : Continuous F :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (deficit_continuous P))).cexp
  have i : Integrable (fun U => (weight P β U : ℂ)) (linkMeasure b.n) := (weight_int b P β).ofReal
  have j := (a.mul (Complex.continuous_ofReal.comp (weight_continuous b P β))).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  dsimp only [Function.comp_apply,F] at j
  rw [centered b,←weight_mass b,←integral_complex_ofReal,←integral_sub j i,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((exp_perSite_int _ _ (weight_continuous b P β)).const_mul _)
  refine .of_forall fun U => ?_
  dsimp only
  rw [←sub_one_mul,norm_mul,Complex.norm_of_nonneg (weight_nonneg _ _ _),←mul_assoc (4*r)]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _ _)
  apply phase_bound p u (perSite_nonneg _ g _)
  rw [norm_mul,norm_neg,Complex.norm_of_nonneg (deficit_nonneg _ _),perSite]
  exact (mul_le_mul_of_nonneg_right h (deficit_nonneg _ _)).trans_eq (by ring)

theorem coupling_disk :
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P : Bool,
      ∀ z : ℂ, ‖z‖ ≤ c * β / (b.n:ℝ)^4 →
        ‖Complex.exp (-z*(6*(b.n:ℂ)^4)) * partition P b.n (β+z) -
          (mass P b.n β : ℂ)‖ ≤ mass P b.n β / 2 ∧ partition P b.n (β+z) ≠ 0 := by
  obtain ⟨C,e,N,t⟩ := vacuum_moment
  refine ⟨1/(16*C),by positivity,N,?_⟩
  intro b j β w k P z s
  have a := positive b P w
  have y : ‖Complex.exp (-z*(6*(b.n:ℂ)^4)) * partition P b.n (β+z) -
      (mass P b.n β : ℂ)‖ ≤ mass P b.n β/2 := by
    have d : 1/(8*C) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    apply (centered_difference b P w (by positivity) d (s.trans_eq (by ring))).trans
    apply (mul_le_mul_of_nonneg_left (t b j β w k P) (by positivity : 0 ≤ 4*(1/(8*C)))).trans_eq
    field_simp
    ring
  refine ⟨y,fun h => ?_⟩
  rw [h,mul_zero,zero_sub,norm_neg,Complex.norm_of_nonneg a.le] at y
  linarith

end ExactContacts.Curvature
