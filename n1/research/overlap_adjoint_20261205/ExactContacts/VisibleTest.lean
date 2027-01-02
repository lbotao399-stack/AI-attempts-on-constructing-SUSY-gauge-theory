import ExactContacts.SmallWitness

/-!
# An interacting bound at the witness scale, with no extra power of the coupling
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb
variable {ε : ℝ}

theorem visible_test (d m : ℕ) (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
      ∀ β r : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → 0 < r →
      ∀ (x : Site b.n) {F : Config b.n → ℂ}, Continuous F → OnCurves d F →
      Supported (region x m) F → Visible (Real.sqrt (β+1)) r F →
      (∫ U, damp (C/r) (F U) * weight false β U ∂linkMeasure b.n) ≤ ε * mass false b.n β := by
  obtain ⟨D,v,M,j⟩ := penalty_mean (8*m)
  obtain ⟨H,u,y⟩ := near_mean d (capacity m+capacity (8*m+1)) v p
  have t : 1 ≤ 2+(8*m:ℕ)*(2*H) := by
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  obtain ⟨C,c,a⟩ := y _ t
  refine ⟨C,c,max M (2*m+2),?_⟩
  intro b n β r w k z x F h e s g
  have q := zero_le_one.trans w
  refine a b β r q k z (enlarged_card x m) h e ?_ (penalty_cont β (origin x m) (8*m))
    (penalty_nonneg q _ _) ?_ (j b (by omega) β w k _) (visible_nearby x q u (by omega) g s)
  · exact fun U V d => s U V fun l b => d l (Finset.mem_union_left _ b)
  exact fun U V d => penalty_agree β fun l b => d l (Finset.mem_union_right _ b)

theorem visible_small (d m : ℕ) (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
      ∀ β r : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → 0 < r →
      ∀ (x : Site b.n) {F : Config b.n → ℂ}, Continuous F → OnCurves d F →
      Supported (region x m) F → Visible (Real.sqrt (β+1)) r F →
      (∫ U in {U | C*‖F U‖ ≤ r}, weight false β U ∂linkMeasure b.n) ≤ ε * mass false b.n β := by
  obtain ⟨C,c,N,y⟩ := visible_test d m (div_pos p (Real.exp_pos 1))
  refine ⟨C,c,N,?_⟩
  intro b i β r w k z x F h e s g
  have m₀ : MeasurableSet {U | C*‖F U‖ ≤ r} :=
    measurableSet_le (measurable_const.mul h.norm.measurable) measurable_const
  have d : Continuous (fun U => damp (C/r) (F U)) := (continuous_const.mul h.norm).neg.rexp
  have j := (d.mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  refine (setIntegral_mono_on (weight_int b false β).integrableOn
    (j.const_mul (Real.exp 1)).integrableOn m₀ ?_).trans ?_
  · intro U a
    dsimp only
    rw [←mul_assoc,damp,←Real.exp_add]
    apply le_mul_of_one_le_left (weight_nonneg _ _ _) (Real.one_le_exp ?_)
    have v : C/r*‖F U‖ ≤ 1 := by rw [div_mul_eq_mul_div,div_le_one z]; exact a
    linarith
  rw [integral_const_mul]
  have v := (setIntegral_le_integral (s:={U | C*‖F U‖ ≤ r}) j
    (.of_forall (fun U => mul_nonneg (damp_nonneg _ _) (weight_nonneg _ _ _)))).trans
      (y b i β r w k z x h e s g)
  apply (mul_le_mul_of_nonneg_left v (Real.exp_pos 1).le).trans_eq
  rw [← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']

end ExactContacts.Fluctuation
