import ChargeLimit.ReflectedKernel

/-! Reflection positivity controls all cross-terms, with different
arities and different real disk samples on the two sides. -/
noncomputable section
open Paper Filter Set
open scoped Topology ComplexConjugate ComplexOrder
namespace ChargeLimit.Reflection
open Ordered GNS Physical Reconstruction
variable {D : Data} {ε R : ℝ} {ι : Type} {s : Finset ι} {u : ι → Word}

lemma finite_radius (hu : ∀ i ∈ s, CompactWord (u i)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i ∈ s, Inside R (u i) := by
  classical
  let S (i : ι) := ⋃ e ∈ (u i).toFinset, tsupport e.2
  have hc : IsCompact (⋃ i ∈ s, S i) :=
    s.isCompact_biUnion fun i hi => (u i).toFinset.isCompact_biUnion
      fun e he => hu _ hi e (List.mem_toFinset.mp he)
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (f:=id) continuousOn_id
  refine ⟨max 0 R,le_max_left _ _,fun i hi e he => ⟨hu _ hi e he,fun x hx => ?_⟩⟩
  refine (hR x (mem_iUnion₂.mpr ⟨i,hi,?_⟩)).trans (le_max_right _ _)
  exact mem_iUnion₂.mpr ⟨e,List.mem_toFinset.mpr he,hx⟩

def combined (D : Data) (ε R : ℝ) (s : Finset ι) (u : ι → Word) (a : ι → ℂ) (v w : ℂ) :=
  form s u a (fun b c => kernel D ε R b c v w)

lemma combined_kernel (h : Ordered.Regular D) (he : 0 < ε) (hR : 0 ≤ R)
    (hu : ∀ i ∈ s, Inside R (u i)) (a : ι → ℂ) :
    AnalyticKernel (combined D ε R s u a) := by
  unfold combined form
  refine analytic_sum s fun i hi => analytic_sum s fun j hj => ?_
  exact (analytic_entry h he hR (hu i hi) (hu j hj) _).const_mul _

lemma combined_nodes (h : Envelope D) (he : 0 < ε) (hR : 0 ≤ R)
    (hu : ∀ i ∈ s, Inside R (u i)) (a : ι → ℂ) (q : Formula) :
    q.quadratic (combined D ε R s u a) =
      form (q.indices ×ˢ s) (fun i => rightWord ε (speed ε R) i.1 0 (u i.2))
        (fun i => q.coeff i.1 * a i.2) (osEntry D) := by
  simp only [Formula.quadratic,Formula.sample,Formula.bar,combined,form,
    Finset.sum_product,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun j hj => ?_
  rw [kernel_node h he hR (hu i hi) (hu j hj),map_mul]
  ring

lemma combined_end (h : Envelope D) (hp : ReflectionPositive D)
    (he : 0 < ε) (hR : 0 ≤ R) (hu : ∀ i ∈ s, Inside R (u i)) (a : ι → ℂ) :
    0 ≤ combined D ε R s u a (conj (endpoint (speed ε R))) (endpoint (speed ε R)) := by
  apply (combined_kernel h.regular he hR hu a).positive
  · intro q
    rw [combined_nodes h he hR hu]
    exact hp _ _ _ fun i hi => placed_past he hR (hu i.2 (Finset.mem_product.mp hi).2) i.1
  simpa [disk,Metric.mem_ball] using endpoint_lt (speed_pos he hR)

theorem ReflectionPositive.compact (hp : ReflectionPositive D) (h : Envelope D) :
    PositiveOn CompactWord (entry D.moment) := by
  intro ι s u a hu
  obtain ⟨R,hR,hb⟩ := finite_radius hu
  have ht : Tendsto (fun ε => combined D ε R s u a
      (conj (endpoint (speed ε R))) (endpoint (speed ε R))) (𝓝[>] 0)
      (𝓝 (form s u a (entry D.moment))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (entry_boundary h.regular hR (u i) (u j) (u i).length).const_mul _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact combined_end h hp he hR hb a

end ChargeLimit.Reflection
