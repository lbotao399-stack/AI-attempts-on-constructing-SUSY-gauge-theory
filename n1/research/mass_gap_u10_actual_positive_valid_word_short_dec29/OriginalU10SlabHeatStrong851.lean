import XuGap.OriginalU06RationalHeatFamily851
import XuGap.OriginalU10SlabPhysicalRead851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped NNReal InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
theorem originalU10SlabHeatStrong851 (v:H):
    Continuous (fun t:ℝ≥0=>S.read (originalWordHeatSymbol851 t) v):=by
  rw [continuous_iff_continuousAt]
  intro t
  exact S.strong (fun r:ℝ≥0=>originalWordHeatSymbol851 r) (originalWordHeatSymbol851 t)
    (fun r=>originalWordHeatBounded851 r.property) (originalWordHeatBounded851 t.property)
    (K:=2) (by
      intro r p
      have unit (a:ℝ≥0):‖originalWordHeatSymbol851 a p‖≤1:=by
        unfold originalWordHeatSymbol851
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.property) (le_max_right _ _))
      exact (norm_sub_le _ _).trans (by linarith [unit r,unit t]))
    (fun p=>by
      have hc:Continuous (fun r:ℝ≥0=> originalWordHeatSymbol851 r p):=by
        unfold originalWordHeatSymbol851
        fun_prop
      exact hc.tendsto t) v

theorem originalU10SlabHeatCont851 {X:Type} [TopologicalSpace X]
    {t:X→ℝ≥0} {f:X→H} (ht:Continuous t)(hf:Continuous f):
    Continuous (fun x=> S.read (originalWordHeatSymbol851 (t x)) (f x)):=by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ha:=tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto x)
  have hb:=tendsto_iff_norm_sub_tendsto_zero.mp (((originalU10SlabHeatStrong851 S (f x)).comp ht).tendsto x)
  have hs:=ha.add hb
  rw [zero_add] at hs
  refine squeeze_zero (fun _=>norm_nonneg _) (fun s=>?_) hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.read (originalWordHeatSymbol851 (t s)) (f x)) _).trans ?_
  rw [←map_sub]
  apply add_le_add_right
  exact ((S.read (originalWordHeatSymbol851 (t s))).le_opNorm _).trans
    (by simpa [originalU06HeatOp851] using (mul_le_mul_of_nonneg_right
      (originalU06HeatOp_norm851 S (t s).property) (norm_nonneg (f s - f x))))
#print axioms originalU10SlabHeatStrong851
#print axioms originalU10SlabHeatCont851
end
end XuGap.NativeSchwartz
