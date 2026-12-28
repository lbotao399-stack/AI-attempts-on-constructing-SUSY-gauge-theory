import XuGap.ActualU1AdmittedPolarityU01
import XuGap.PathCalculus

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}

theorem PathC1.complex {f : ℝ × X → ℝ} (hf : PathC1 f p) :
    PathC1 (fun z => (f z : ℂ)) p :=
  hf.post Complex.ofRealCLM

theorem PathC1.real {f : ℝ × X → ℂ} (hf : PathC1 f p) :
    PathC1 (fun z => (f z).re) p :=
  hf.post Complex.reCLM

variable {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ × X → Matrix I I ℂ}

theorem PathC1.entry (h : PathC1 M p) (i j : I) :
    PathC1 (fun z => M z i j) p :=
  h.post (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

theorem pathSpeed_entry (h : PathC1 M p) (i j : I) :
    pathSpeed (fun z => M z i j) p = pathSpeed M p i j :=
  by
    let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    have hL : HasFDerivAt L L (M p) := L.hasFDerivAt
    exact (hL.comp_hasDerivAt p.1 h.at_point).deriv

theorem pathC1_matrix (h : ∀ i j, PathC1 (fun z => M z i j) p) :
    PathC1 M p := by
  have he : M = fun z => ∑ i, ∑ j, M z i j • stdBasisMatrix i j (1 : ℂ) := by
    funext z
    ext i j
    simp [Matrix.sum_apply,Matrix.smul_apply,stdBasisMatrix,ite_and]
  rw [he]
  refine pathC1_sum _ (fun i _ => pathC1_sum _ (fun j _ => ?_))
  exact (h i j).smul (pathC1_const _)

theorem PathC1.tr (h : PathC1 M p) :
    PathC1 (fun z => Matrix.trace (M z)) p :=
  pathC1_sum Finset.univ (A := fun i z => M z i i) (fun i _ => h.entry i i)

theorem PathC1.traceReal {U : ℝ × X → Mat2} (h : PathC1 U p) :
    PathC1 (fun z => traceReal (U z)) p := h.tr.real

end XuGap

#print axioms XuGap.PathC1.complex
#print axioms XuGap.PathC1.real
#print axioms XuGap.PathC1.entry
#print axioms XuGap.pathSpeed_entry
#print axioms XuGap.pathC1_matrix
#print axioms XuGap.PathC1.tr
#print axioms XuGap.PathC1.traceReal
