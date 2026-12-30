import WilsonPatch.FrameTree

/-!
# A lower bound using the gauge orbit of a box of links
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 475000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

variable {φ : SU2 → ℝ}

theorem frame_smaller (p : ∀ u, 0 ≤ φ u) (r : ∀ u, φ u ≤ 1)
    (θ V : Config n) (g : Sites n) (A : Config n) :
    frameTest φ θ V g A ≤ ∏ z ∈ branches n, linkTest φ θ V g A (anchor z) := by
  let s := (branches n).image anchor
  let f := linkTest φ θ V g A
  have e : (∏ i ∈ s, f i) = ∏ z ∈ branches n, linkTest φ θ V g A (anchor z) :=
    prod_image anchor_inj.injOn
  rw [←e]
  change (∏ i, f i) ≤ _
  rw [←prod_sdiff (subset_univ s)]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => p _) (prod_le_one
    (fun _ _ => p _) (fun _ _ => r _))

theorem framed (h : Continuous φ) (p : ∀ u, 0 ≤ φ u) (r : ∀ u, φ u ≤ 1)
    (θ V A : Config n) {B Y : ℝ} (b : 0 ≤ B) (a : 0 ≤ Y)
    (q : ∀ g : Sites n, 0 < frameTest φ θ V g A → B ≤ Y) :
    B * (∫ g, frameTest φ θ V g A ∂haarGrid (Site n)) ≤
      Y * (∫ u, φ u ∂gaugeHaar) ^ (n^4-1) := by
  let f (g : Sites n) := ∏ z ∈ branches n, linkTest φ θ V g A (anchor z)
  have d : Continuous f := continuous_finset_prod _ fun z _ =>
    fixed_site_cont h θ V A (anchor z)
  have c : Continuous (fun g => frameTest φ θ V g A) :=
    continuous_finset_prod _ fun p _ => fixed_site_cont h θ V A p
  have u (g : Sites n) : B * frameTest φ θ V g A ≤ Y * f g := by
    by_cases s : 0 < frameTest φ θ V g A
    · exact mul_le_mul (q g s) (frame_smaller p r _ _ _ _) s.le a
    · exact (mul_nonpos_of_nonneg_of_nonpos b (not_lt.mp s)).trans
        (mul_nonneg a (prod_nonneg fun _ _ => p _))
  rw [←tree_mean h θ V A,←integral_const_mul,←integral_const_mul]
  exact integral_mono ((c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul B)
    ((d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul Y) u

theorem averaged (h : Continuous φ) (θ V : Config n) :
    (∫ A, (∫ g, frameTest φ θ V g A ∂haarGrid (Site n)) ∂linkMeasure n) =
      (∫ u, φ u ∂gaugeHaar) ^ (4*n^4) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure;infer_instance
  have d := integral_integral_swap (μ:=haarGrid (Site n)) (ν:=linkMeasure n) (f:=frameTest φ θ V)
    ((joint_cont h θ V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [←d]
  simp_rw [frame_average h]
  simp

theorem box_floor (h : Continuous φ) (p : ∀ u, 0 ≤ φ u) (r : ∀ u, φ u ≤ 1)
    (t : 0 < ∫ u, φ u ∂gaugeHaar) (θ V : Config n)
    {F : Config n → ℝ} (c : Integrable F (linkMeasure n)) (a : ∀ A, 0 ≤ F A)
    {B : ℝ} (b : 0 ≤ B)
    (q : ∀ A g, 0 < frameTest φ θ V g A → B ≤ F A) :
    B * (∫ u, φ u ∂gaugeHaar)^(3*n^4+1) ≤ ∫ A, F A ∂linkMeasure n := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure;infer_instance
  have d : Integrable (Function.uncurry (frameTest φ θ V)) ((haarGrid (Site n)).prod (linkMeasure n)) :=
    (joint_cont h θ V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z := integral_mono (d.integral_prod_right.const_mul B)
    (c.mul_const ((∫ u, φ u ∂gaugeHaar)^(n^4-1))) (fun A => framed h p r θ V A b (a A) (q A))
  rw [integral_const_mul,integral_mul_const] at z
  have e : 3*n^4+1+(n^4-1) = 4*n^4 := by
    have v : 0 < n^4 := pow_pos (NeZero.pos n) _
    omega
  apply le_of_mul_le_mul_right _ (pow_pos t (n^4-1))
  rw [mul_assoc,←pow_add,e,←averaged h θ V]
  exact z

#print axioms XuGap.MagneticGrid.WilsonPatch.frame_smaller
#print axioms XuGap.MagneticGrid.WilsonPatch.framed
#print axioms XuGap.MagneticGrid.WilsonPatch.averaged
#print axioms XuGap.MagneticGrid.WilsonPatch.box_floor

end XuGap.MagneticGrid.WilsonPatch
