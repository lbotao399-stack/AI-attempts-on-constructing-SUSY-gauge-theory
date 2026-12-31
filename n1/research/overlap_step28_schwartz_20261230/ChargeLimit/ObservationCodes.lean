import ChargeLimit.ChamberData
import ChargeLimit.ChamberDense

/-! A second countable parameter space for arbitrary finite linear
combinations of ordered tests at mixed lengths. Continuity of
evaluation is needed only at the limiting table. -/
noncomputable section
open Paper Filter Set TopologicalSpace
open scoped Topology
namespace ChargeLimit.Observation
open Ordered

abbrev Letter := Σ k : ℕ, Σ _ : Fin k → Paper.Field, Σ n : ℕ, ↥(localTests k n)
abbrev Code := Σ d : ℕ, Fin d → ℂ × Letter

def read (p : Letter) (D : Data) : ℂ := D.get p.2.1 p.2.2.2.val

def eval (c : Code) : Data → ℂ := ∑ i, (c.2 i).1 • read (c.2 i).2

def combinations : Submodule ℂ (Data → ℂ) := Submodule.span ℂ (range read)

lemma local_second (k n : ℕ) : SecondCountableTopology ↥(localTests k n) := by
  letI : SeparableSpace ↥(localTests k n) :=
    ⟨range (sampleAt k n),countable_range _,sample_dense k n⟩
  haveI : (uniformity (SchwartzMap (Points k) ℂ)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  haveI : (uniformity ↥(localTests k n)).IsCountablyGenerated := by
    rw [uniformity_subtype]
    infer_instance
  exact UniformSpace.secondCountable_of_separable _

theorem code_second : SecondCountableTopology Code := by
  haveI : ∀ k n, SecondCountableTopology ↥(localTests k n) := local_second
  unfold Code Letter
  infer_instance

lemma continuous_read {D : Data} (h : LocalLinear D) : Continuous (fun p => read p D) := by
  refine continuous_sigma_iff.mpr fun k => continuous_sigma_iff.mpr fun l =>
    continuous_sigma_iff.mpr fun n => ?_
  obtain ⟨F,hF⟩ := h l n
  exact F.continuous.congr (fun f => (hF f).symm)

lemma continuous_eval {D : Data} (h : LocalLinear D) : Continuous (fun c => eval c D) := by
  refine continuous_sigma_iff.mpr fun d => ?_
  simp only [eval,Finset.sum_apply,Pi.smul_apply]
  have hp (i : Fin d) : Continuous (fun c : Fin d → ℂ × Letter => c i) := continuous_apply i
  refine continuous_finsetSum Finset.univ (fun i _ => ?_)
  exact (continuous_fst.comp (hp i)).mul
      ((continuous_read h).comp (continuous_snd.comp (hp i)))

lemma ordered_mem {k : ℕ} (l : Fin k → Paper.Field) {f} (h : TimeOrdered (k:=k) f) :
    (fun D : Data => D.get l f) ∈ combinations := by
  obtain ⟨n,hn⟩ := order_iff_local.mp h
  exact Submodule.subset_span ⟨⟨k,l,n,f,hn⟩,rfl⟩

theorem encode {F : Data → ℂ} (h : F ∈ combinations) : ∃ c : Code, eval c = F := by
  classical
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let e := (w.support.equivFin).symm
  refine ⟨⟨w.support.card,fun i => (w (e i).val,(e i).val)⟩,?_⟩
  rw [← hw,Finsupp.sum,← Finset.sum_attach]
  exact e.sum_comp (fun i => w i.val • read i.val)

end ChargeLimit.Observation
