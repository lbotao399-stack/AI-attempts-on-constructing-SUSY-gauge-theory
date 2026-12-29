import XuGap.Sprint12JointForm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closure through a direct integral with varying fibres

The section representatives need not be linear pointwise. Only the L²
distance formula is used, so all intertwining statements can be a.e. for
each vector separately. No global adjoint or decomposability of an
unbounded closure is assumed.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.Sprint12
variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  {H : Type*} [NormedAddCommGroup H]
  {E : Λ → Type*} [∀ a, NormedAddCommGroup (E a)]

structure Sections (μ : Measure Λ) (H : Type*) [NormedAddCommGroup H]
    (E : Λ → Type*) [∀ a, NormedAddCommGroup (E a)] where
  read : H → (a : Λ) → E a
  meas : ∀ x y, AEStronglyMeasurable (fun a => dist (read x a) (read y a)) μ
  metric : ∀ x y, eLpNorm (fun a => dist (read x a) (read y a)) 2 μ =
    ENNReal.ofReal (dist x y)

namespace Sections
variable (J : Sections μ H E)

theorem faithful {x y : H} (h : ∀ᵐ a ∂μ, J.read x a = J.read y a) : x = y := by
  have z : (fun a => dist (J.read x a) (J.read y a)) =ᵐ[μ] 0 := by
    filter_upwards [h] with a ha
    simp [ha]
  have e := (eLpNorm_eq_zero_iff (J.meas x y) (by norm_num : (2:ENNReal) ≠ 0)).mpr z
  rw [J.metric, ENNReal.ofReal_eq_zero] at e
  exact dist_eq_zero.mp (le_antisymm e dist_nonneg)

theorem subsequence {f : ℕ → H} {x : H} (h : Tendsto f atTop (𝓝 x)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ a ∂μ, Tendsto (fun n => J.read (f (s n)) a) atTop (𝓝 (J.read x a)) := by
  let d := fun n a => dist (J.read (f n) a) (J.read x a)
  have t : TendstoInMeasure μ d atTop (0 : Λ → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ENNReal) ≠ 0)
      (fun n => J.meas (f n) x) aestronglyMeasurable_zero
    simp only [sub_zero, J.metric]
    simpa using (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_dist_tendsto_zero.mp h)
  obtain ⟨s,hs,ha⟩ := t.exists_seq_tendsto_ae
  refine ⟨s,hs,?_⟩
  filter_upwards [ha] with a hlim
  exact tendsto_iff_dist_tendsto_zero.mpr hlim

variable [NormedSpace ℂ H] [∀ a, NormedSpace ℂ (E a)]
  {T : H →ₗ.[ℂ] H} {F : (a : Λ) → E a →ₗ.[ℂ] E a}

/-- Agreement is required only on the starting graph, with a null set
allowed to depend on the vector. -/
def OnCore (T : H →ₗ.[ℂ] H) (F : (a : Λ) → E a →ₗ.[ℂ] E a) : Prop :=
  ∀ u : T.domain, ∀ᵐ a ∂μ, (J.read u a,J.read (T u) a) ∈ (F a).graph

theorem aeGraph (h : J.OnCore T F) (hf : ∀ᵐ a ∂μ, (F a).IsClosable)
    {p : H × H} (hp : p ∈ T.graph.topologicalClosure) :
    ∀ᵐ a ∂μ, (J.read p.1 a,J.read p.2 a) ∈ (F a).closure.graph := by
  obtain ⟨f,hf₀,ht⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure (T.graph : Set (H × H)) from hp)
  obtain ⟨s,hs,hx⟩ := J.subsequence ht.fst_nhds
  obtain ⟨t,ht',hy⟩ := J.subsequence (ht.snd_nhds.comp hs.tendsto_atTop)
  have every : ∀ᵐ a ∂μ, ∀ n : ℕ, (J.read (f n).1 a,J.read (f n).2 a) ∈ (F a).graph := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨u,hu⟩ := T.mem_graph_iff'.mp (hf₀ n)
    rw [← hu]
    exact h u
  filter_upwards [hf,hx,hy,every] with a ha ha₁ ha₂ hmem
  refine ha.closure_isClosed.mem_of_tendsto
    ((ha₁.comp ht'.tendsto_atTop).prodMk_nhds ha₂) ?_
  filter_upwards with n
  exact LinearPMap.le_graph_of_le (F a).le_closure (hmem (s (t n)))

/-- Closability is deduced on the total space, even when only the
fibrewise restrictions of the initial operator are known to be closable. -/
theorem closable (h : J.OnCore T F) (hf : ∀ᵐ a ∂μ, (F a).IsClosable) :
    T.IsClosable := by
  refine ⟨T.graph.topologicalClosure.toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq]
  intro p hp hz
  have h0 : ((0 : H), (0 : H)) ∈ T.graph.topologicalClosure :=
    T.graph.topologicalClosure.zero_mem
  apply J.faithful
  filter_upwards [J.aeGraph h hf hp,J.aeGraph h hf h0] with a h₁ h₂
  have sub := (F a).closure.graph.sub_mem h₁ h₂
  have e := (F a).closure.graph_fst_eq_zero_snd sub (by simp [hz])
  exact sub_eq_zero.mp e

theorem closedAction (h : J.OnCore T F) (hf : ∀ᵐ a ∂μ, (F a).IsClosable)
    {x y : H} (hg : (x,y) ∈ T.closure.graph) :
    ∀ᵐ a ∂μ, (J.read x a,J.read y a) ∈ (F a).closure.graph := by
  rw [← (J.closable h hf).graph_closure_eq_closure_graph] at hg
  exact J.aeGraph h hf hg

end Sections
end XuGap.Sprint12

#print axioms XuGap.Sprint12.Sections.faithful
#print axioms XuGap.Sprint12.Sections.subsequence
#print axioms XuGap.Sprint12.Sections.aeGraph
#print axioms XuGap.Sprint12.Sections.closable
#print axioms XuGap.Sprint12.Sections.closedAction
