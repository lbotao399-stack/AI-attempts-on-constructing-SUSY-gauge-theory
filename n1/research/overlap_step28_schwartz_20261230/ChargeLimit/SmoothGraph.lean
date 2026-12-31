import ChargeLimit.CoreAction
import ChargeLimit.SymbolRead

/-! Smearing a vector and its generator together gives a point
of the graph closure, even for a nonclosed invariant domain. -/
noncomputable section
open Filter MeasureTheory Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral

lemma integral_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (M : Submodule ℂ E) (f : X → E) (hc : Continuous f) (hf : Integrable f)
    (h : ∀ x, f x ∈ M) : (∫ x, f x) ∈ M.topologicalClosure := by
  let K := M.topologicalClosure
  letI : IsClosed (K : Set E) := M.isClosed_topologicalClosure
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let g : X → K := fun x => ⟨f x,M.le_topologicalClosure (h x)⟩
  have hg : Continuous g := hc.subtype_mk _
  have hi : Integrable g := hf.norm.mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun _ => le_rfl)
  change (∫ x, K.subtypeL (g x)) ∈ K
  rw [K.subtypeL.integral_comp_comm hi]
  exact Subtype.property _

namespace Rep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : Rep H} {D : Submodule ℂ H}

def slopeOp (R : Rep H) (f : Test) (q : Fin 4 → ℂ) : R.algebra := ∑ μ, q μ • R.B f μ

namespace Core
variable (C : R.Core D) (q : Fin 4 → ℂ)

lemma slope_apply {f : Test} (hf : HasCompactSupport (⇑f)) (v : D) :
    (R.slopeOp f q).val v = R.smear f (C.combine q v) := by
  change R.eval v (R.slopeOp f q) = _
  simp only [slopeOp,map_sum,map_smul,combine_apply,eval_apply,C.smear_P hf]

lemma smear_graph (f : Test) (v : D) :
    (R.smear f v,R.smear f (C.combine q v)) ∈ (operator (C.combine q)).graph.topologicalClosure := by
  rw [smear_apply,smear_apply,← integral_pair (R.integrable f (v:H)) (R.integrable f _)]
  refine integral_closure _ _ ((f.continuous.smul (R.cont _)).prodMk
    (f.continuous.smul (R.cont _))) ((R.integrable f _).prodMk (R.integrable f _)) ?_
  intro x
  rw [← C.move_sum q x v]
  exact (operator (C.combine q)).graph.smul_mem (f x)
    ((operator (C.combine q)).mem_graph (C.act x v))

lemma closed_graph {f : Test} (hf : HasCompactSupport (⇑f)) (v : H) :
    ((R.A f).val v,(R.slopeOp f q).val v) ∈ (operator (C.combine q)).graph.topologicalClosure := by
  have hs := (operator (C.combine q)).graph.isClosed_topologicalClosure.preimage
    ((R.A f).val.continuous.prodMk (R.slopeOp f q).val.continuous)
  refine closure_minimal ?_ hs (C.dense v)
  intro u hu
  change (R.smear f (⟨u,hu⟩ : D),(R.slopeOp f q).val (⟨u,hu⟩ : D)) ∈
    (operator (C.combine q)).graph.topologicalClosure
  rw [C.slope_apply q hf]
  exact C.smear_graph q _ _

def Nonnegative : Prop := ∀ v : D, 0 ≤ (⟪(v:H),C.combine q v⟫_ℂ).re

lemma positive {f : Test} (hf : HasCompactSupport (⇑f)) (h : C.Nonnegative q) (v : H) :
    0 ≤ (⟪(R.A f).val v,(R.slopeOp f q).val v⟫_ℂ).re := by
  have hs : IsClosed {p : H × H | 0 ≤ (⟪p.1,p.2⟫_ℂ).re} := isClosed_le continuous_const
    (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hm : ((operator (C.combine q)).graph : Set (H × H)) ⊆ {p : H × H | 0 ≤ (⟪p.1,p.2⟫_ℂ).re} := by
    intro p hp
    obtain ⟨u,rfl⟩ := (operator (C.combine q)).mem_graph_iff'.mp hp
    exact h u
  exact closure_minimal hm hs (C.closed_graph q hf v)

end Core
end Rep
end ChargeLimit.Spectral
