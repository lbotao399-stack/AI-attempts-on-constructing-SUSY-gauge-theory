import CompactHeatWords
import CompactGramLimit
/-! Density of the *actual* compact plant span: the cutoff converges
in full Schwartz topology and hence in Gram norm, not just pointwise. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace SchwartzMap
open Filter Set Paper.CanonicalOS Step19Prep.Generator Step19Prep.Spectral
open Step18.Canonical Step19Prep.Actual
namespace Step19Prep.HeatCore
variable {S : Hierarchy} {R : LabelReflection} {axis : Fin 4} {u : ℝ}
variable (G : YM.Kernel.Gram (halfGram S actualJointTensor R axis u))

theorem compact_plant_tendsto (w : HalfWord axis u) :
    Tendsto (fun n : ℕ=>G.plant (w.compactCutoff n).val) atTop (𝓝 (G.plant w)) := by
  let a := fun n : ℕ=>G.plant (w.compactCutoff n).val
  let b := G.plant w
  have h11 : Tendsto (fun n=>inner ℂ (a n) (a n)) atTop (𝓝 (inner ℂ b b)) := by
    simp only [a,b,G.measure]
    exact sourceGram_tendsto S R axis u w.val.labels w.val.labels
      (compactCutoff_tendsto w.val.test) (compactCutoff_tendsto w.val.test)
  have h10 : Tendsto (fun n=>inner ℂ (a n) b) atTop (𝓝 (inner ℂ b b)) := by
    simp only [a,b,G.measure]
    exact sourceGram_tendsto S R axis u w.val.labels w.val.labels
      (compactCutoff_tendsto w.val.test) tendsto_const_nhds
  have h01 : Tendsto (fun n=>inner ℂ b (a n)) atTop (𝓝 (inner ℂ b b)) := by
    simp only [a,b,G.measure]
    exact sourceGram_tendsto S R axis u w.val.labels w.val.labels
      tendsto_const_nhds (compactCutoff_tendsto w.val.test)
  have hd : Tendsto (fun n=>inner ℂ (a n-b) (a n-b)) atTop (𝓝 0) := by
    simp only [inner_sub_left,inner_sub_right]
    simpa using ((h11.sub h01).sub (h10.sub (tendsto_const_nhds (x:=inner ℂ b b))))
  have hn := (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Function.comp_def,Complex.zero_re,Real.sqrt_zero] at hn
  change Tendsto (fun n=>dist (a n) b) atTop (𝓝 0)
  simp only [dist_eq_norm]
  exact hn.congr (fun n=> (norm_eq_sqrt_re_inner (𝕜:=ℂ) (a n-b)).symm)

theorem compactPlantSpan_dense : Dense (compactPlantSpan (G:=G) : Set G.H) := by
  rw [dense_iff_closure_eq,←Submodule.topologicalClosure_coe]
  have hle : Submodule.span ℂ (Set.range G.plant)≤(compactPlantSpan (G:=G)).topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change G.plant w∈(compactPlantSpan (G:=G)).topologicalClosure
    rw [←SetLike.mem_coe,Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto (compact_plant_tendsto G w)
      (Eventually.of_forall fun n=>compactPlant_mem_span (w.compactCutoff n))
  have hd : Dense ((compactPlantSpan (G:=G)).topologicalClosure : Set G.H) :=
    G.dense.mono hle
  have hc : IsClosed ((compactPlantSpan (G:=G)).topologicalClosure : Set G.H) := by
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  exact hc.closure_eq.symm.trans hd.closure_eq

end Step19Prep.HeatCore
