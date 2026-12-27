import XuGap.GraphInverse

/-!
# Commutation on the graph of every smooth smear at sufficiently large parameter
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {t u : ℝ}
    {R U : H →L[ℂ] H} {F : Module.End ℂ D}

def fieldGraph (F : Module.End ℂ D) : Submodule ℂ (H × H) :=
  (LinearMap.range (D.subtype.prod (D.subtype.comp F))).topologicalClosure

def PreservesGraph (R : H →L[ℂ] H) (F : Module.End ℂ D) : Prop :=
  Set.MapsTo (R.prodMap R) (fieldGraph F : Set (H × H)) (fieldGraph F : Set (H × H))

def SmoothSmear (N F : Module.End ℂ D) : Prop :=
  ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C * ‖(N^m) x‖

theorem fieldGraph_mem (F : Module.End ℂ D) (x : D) :
    ((x : H),(F x : H)) ∈ fieldGraph F :=
  Submodule.le_topologicalClosure _ ⟨x,rfl⟩

theorem fieldGraph_closed (F : Module.End ℂ D) :
    IsClosed (fieldGraph F : Set (H × H)) := isClosed_closure

theorem core_graph (R : H →L[ℂ] H) (F : Module.End ℂ D)
    (e : ∀ x : D, (R x,R (F x)) ∈ fieldGraph F) : PreservesGraph R F := by
  have h : Set.MapsTo (R.prodMap R)
      (LinearMap.range (D.subtype.prod (D.subtype.comp F)) : Set (H × H))
      (fieldGraph F : Set (H × H)) := by
    rintro _ ⟨x,rfl⟩
    exact e x
  have g := h.closure (R.prodMap R).continuous
  rw [(fieldGraph_closed F).closure_eq] at g
  exact g

theorem core_approximation (a : PowerCore N) {m : ℕ}
    (d : DenseRange fun x : D => ((N^m) (corePencil S t x) : H))
    {C : ℝ} (k : ∀ x, ‖F x‖ ≤ C * ‖(N^m) x‖) (x : D) :
    ∃ y : ℕ → D, Tendsto (fun n => (corePencil S t (y n) : H)) atTop (𝓝 (x : H)) ∧
      Tendsto (fun n => (F (corePencil S t (y n)) : H)) atTop (𝓝 (F x : H)) := by
  obtain ⟨z,hz,h⟩ := mem_closure_iff_seq_limit.mp (d ((N^m) x))
  choose y hy using hz
  have g : Tendsto (fun n => ‖(N^m) (corePencil S t (y n) - x)‖) atTop (𝓝 0) := by
    simp only [map_sub,Submodule.coe_norm,Submodule.coe_sub]
    simpa only [hy] using (tendsto_iff_norm_sub_tendsto_zero.mp h)
  refine ⟨y,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => a.grow m (corePencil S t (y n) - x)) g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using g.const_mul C)
  simpa only [map_sub,Submodule.coe_norm,Submodule.coe_sub] using
    k (corePencil S t (y n) - x)

theorem CoreInverse.graph (r : CoreInverse S t R) (a : PowerCore N)
    {m : ℕ} (d : DenseRange fun x : D => ((N^m) (corePencil S t x) : H))
    {C : ℝ} (k : ∀ x, ‖F x‖ ≤ C * ‖(N^m) x‖) (e : Commute S F) :
    PreservesGraph R F := by
  apply core_graph
  intro x
  obtain ⟨y,h,g⟩ := core_approximation a d k x
  have k' (v : D) : F (corePencil S t v) = corePencil S t (F v) := by
    have l : S (F v) = F (S v) := DFunLike.congr_fun e.eq v
    simp only [corePencil,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_add,map_smul,l]
  apply (fieldGraph_closed F).mem_of_tendsto
    ((R.continuous.continuousAt.tendsto.comp h).prodMk_nhds (R.continuous.continuousAt.tendsto.comp g))
  filter_upwards with n
  simp only [Function.comp_apply,k',r.inverse]
  exact fieldGraph_mem F _

#print axioms XuGap.fieldGraph_mem
#print axioms XuGap.fieldGraph_closed
#print axioms XuGap.core_graph
#print axioms XuGap.core_approximation
#print axioms XuGap.CoreInverse.graph

end XuGap
