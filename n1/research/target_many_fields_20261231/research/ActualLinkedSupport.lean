import ActualKernelReindex
import XuGap.ActualU1GaugeAdmissionU01
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Nonzero original coarse gauge support on the actual doubled owner's
physical linked field. This is a support implication, not a change of
measure, density equality or definition of a new history. -/
namespace Step17Source.Occupied.Reindex
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01

/-- The original smooth collar uses exp(-1/t) glued flat to zero. -/
theorem bump_eq_glue (A : Mat2) :
    cutoffBump A = expNegInvGlue (1-(240:ℝ)^2*(2-traceReal A)) := by
  unfold cutoffBump expNegInvGlue
  split_ifs <;> try linarith

theorem bump_continuous : Continuous cutoffBump := by
  have h : Continuous (fun A : Mat2 => 1-(240:ℝ)^2*(2-traceReal A)) := by
    unfold traceReal
    fun_prop
  rw [show cutoffBump = fun A => expNegInvGlue (1-(240:ℝ)^2*(2-traceReal A)) from funext bump_eq_glue]
  exact (expNegInvGlue.contDiff (n:=1)).continuous.comp h

theorem bump_nonnegative (A : Mat2) : 0 ≤ cutoffBump A := by
  rw [bump_eq_glue]
  exact expNegInvGlue.nonneg _

theorem bump_pos_chord (g : SU2) (h : ‖(1:Mat2)-fundamental g‖ < (1/240:ℝ)) :
    0 < cutoffBump (fundamental g) := by
  rw [bump_eq_glue]
  apply expNegInvGlue.pos_of_pos
  have b := fundamental_chord_sq g
  nlinarith [norm_nonneg ((1:Mat2)-fundamental g)]

theorem fundamental_continuous : Continuous fundamental :=
  continuous_subtype_val.comp continuous_subtype_val

/-- Strictly positive original convolution collar. The actual positive Haar
neighborhood is obtained by continuity and nonzero value at v=1. -/
theorem collar_pos_chord (g : SU2) (h : ‖(1:Mat2)-fundamental g‖ < (1/240:ℝ)) :
    0 < collar (fundamental g) := by
  let F : SU2 → ℝ := fun v => cutoffBump (fundamental v) *
    cutoffBump (star (fundamental g) * fundamental v)
  have hc : Continuous F :=
    (bump_continuous.comp fundamental_continuous).mul
      (bump_continuous.comp (continuous_const.mul fundamental_continuous))
  have hg : 0 < cutoffBump (star (fundamental g)) := by
    rw [← fund_inv]
    apply bump_pos_chord
    rw [fund_inv,show (1:Mat2)-star (fundamental g) = star (1-fundamental g) by rw [star_sub,star_one],norm_star]
    exact h
  have h1 : 0 < cutoffBump (fundamental (1:SU2)) := by
    apply bump_pos_chord
    change ‖(1:Mat2)-1‖ < (1/240:ℝ)
    norm_num
  have hf : F 1 ≠ 0 := by
    change cutoffBump (fundamental (1:SU2)) *
      cutoffBump (star (fundamental g) * fundamental (1:SU2)) ≠ 0
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl,mul_one]
    change 0 < cutoffBump (1:Mat2) at h1
    exact mul_ne_zero h1.ne' hg.ne' 
  change 0 < ∫ v, F v ∂gaugeHaar
  haveI : Measure.IsOpenPosMeasure gaugeHaar := by
    unfold gaugeHaar XuGap.ActualSU2HaarU01.haar
    infer_instance
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace F) (fun v => mul_nonneg (bump_nonnegative _) (bump_nonnegative _)) hf

variable (N : ℕ+)

theorem plaquette_equal (cut : Paper.Lattice N) (U : Paper.GaugeField N)
    (x : SourceSite N) (i j : Fin 4) :
    plaquette (sourceConfig N cut U) x i j =
      (Paper.plaquette U (siteEquiv N cut x) i j).val := by
  unfold plaquette Paper.plaquette
  simp only [sourceConfig,fundamental,XuGap.ActualSU2HaarU01.mat,sourceLink,advance_equal]
  change _ = (U (siteEquiv N cut x,i)).val * (U (siteEquiv N cut x + Paper.unitStep i,j)).val *
    (star ((U (siteEquiv N cut x,j)).val * (U (siteEquiv N cut x + Paper.unitStep j,i)).val))
  rw [star_mul, mul_assoc _ (star _) (star _)]

/-- The literal cutoff gives a coarse chord of at most 4/1000 on each
actual linked plaquette, strictly smaller than the original bump radius. -/
theorem linked_chord_small (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (x : SourceSite N) {i j : Fin 4} (hij : i<j) :
    ‖(1:Mat2)-plaquette (linkedConfig N U) x i j‖ < (1/240:ℝ) := by
  unfold linkedConfig
  rw [plaquette_equal,norm_sub_rev]
  have h := Paper.loop_size U (Paper.wilson_small hc hw) (siteEquiv N (targetCut N) x) hij.ne
  change ‖(Paper.plaquette (Paper.fermionLinks U) (siteEquiv N (targetCut N) x) i j).val-1‖ ≤ 4*(1/1000:ℝ) at h
  exact h.trans_lt (by norm_num)

/-- The exact complete original coarse gaugeDensity is positive on the
literal owner's fine nonzero support. No equality of densities or Haar
laws is asserted. This discharges the old occupied theorem's nonzero
support input at those actual linked configurations. -/
theorem linked_original_density_pos (β β₀ : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) :
    0 < gaugeDensity β₀ (linkedConfig N U) := by
  unfold gaugeDensity
  apply Finset.prod_pos
  intro x _
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split_ifs with hij
  · unfold plaquetteWeight
    apply mul_pos (Real.exp_pos _)
    rw [← plaquette_group_matrix]
    apply collar_pos_chord
    rw [plaquette_group_matrix]
    exact linked_chord_small N β hc U hw x hij
  · exact zero_lt_one

theorem linked_original_density_ne (β β₀ : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) :
    gaugeDensity β₀ (linkedConfig N U) ≠ 0 :=
  (linked_original_density_pos N β β₀ hc U hw).ne'

end
end Step17Source.Occupied.Reindex

#print axioms Step17Source.Occupied.Reindex.bump_eq_glue
#print axioms Step17Source.Occupied.Reindex.bump_continuous
#print axioms Step17Source.Occupied.Reindex.bump_pos_chord
#print axioms Step17Source.Occupied.Reindex.collar_pos_chord
#print axioms Step17Source.Occupied.Reindex.plaquette_equal
#print axioms Step17Source.Occupied.Reindex.linked_chord_small
#print axioms Step17Source.Occupied.Reindex.linked_original_density_pos
#print axioms Step17Source.Occupied.Reindex.linked_original_density_ne
