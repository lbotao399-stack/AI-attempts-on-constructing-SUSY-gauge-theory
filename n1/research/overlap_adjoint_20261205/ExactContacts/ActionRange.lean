import ExactContacts.WarmPair

/-!
# Cutoff-independent lower and upper bounds for the action per site
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
variable {L : ℝ}

theorem perSite_lower (P : Bool) (g : 0 ≤ β) (l : 1 ≤ L)
    {F : Config n → ℝ} (u : Continuous F) (w : ∀ U, 0 ≤ F U)
    (h : (∫ U in outside P n β L, F U ∂linkMeasure n) ≤
      (1/2:ℝ)^(n^4)*(∫ U, F U ∂linkMeasure n)) :
    1/(8*L^2)*(∫ U, F U ∂linkMeasure n) ≤
      ∫ U, perSite P β U * F U ∂linkMeasure n := by
  have j : 0 < n := NeZero.pos _
  have i : Integrable F (linkMeasure n) :=
    u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have d := ((perSite_continuous P β).mul u).integrable_of_hasCompactSupport
    (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have t := outside_meas P n β L
  have a := integral_add_compl t i
  have e := h.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num) (pow_ne_zero 4 j.ne')) (integral_nonneg w))
  have z : 1/2*(∫ U, F U ∂linkMeasure n) ≤ ∫ U in (outside P n β L)ᶜ, F U ∂linkMeasure n :=
    by linarith only [a,e]
  apply le_trans _ (setIntegral_le_integral (s:=(outside P n β L)ᶜ) d
    (.of_forall (fun U => mul_nonneg (perSite_nonneg P g U) (w U))))
  rw [show 1/(8*L^2)=1/(4*L^2)*(1/2:ℝ) by ring, mul_assoc]
  apply (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 1/(4*L^2))).trans
  rw [← integral_const_mul]
  refine setIntegral_mono_on (i.const_mul _).integrableOn d.integrableOn t.compl fun U y => ?_
  apply mul_le_mul_of_nonneg_right _ (w U)
  have v : 1/(2*L^2)*(n:ℝ)^4 ≤ β * deficit P U :=
    (not_le.mp (fun r => y (Or.inl r))).le
  rw [perSite,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) v

def mean (P : Bool) (n : ℕ) [NeZero n] (β : ℝ) :=
  (∫ U, deficit P U * weight P β U ∂linkMeasure n) / mass P n β

theorem perSite_mean (b : Geometry) (P : Bool) (β : ℝ) :
    (∫ U, perSite P β U * weight P β U ∂linkMeasure b.n) =
      β/(2*(b.n:ℝ)^4)*(∫ U, deficit P U * weight P β U ∂linkMeasure b.n) := by
  rw [←integral_const_mul]
  exact integral_congr_ae (.of_forall fun U => by unfold perSite; ring)

end ExactContacts.Curvature
