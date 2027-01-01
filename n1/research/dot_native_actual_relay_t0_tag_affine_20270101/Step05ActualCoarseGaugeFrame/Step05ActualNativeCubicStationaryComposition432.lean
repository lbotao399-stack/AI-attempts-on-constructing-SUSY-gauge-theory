import Step05ActualNativeCubicPartition432
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Third-order composition on a stationary curve. All real
Faà di Bruno mixed terms are retained, and killed only by the
actual zero first differential and supplied stationary Hessian
against the same curve acceleration. This is a generic receiver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff
open OrderedFinpartition
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem rawTopNativeCubicStationaryComposition432(F:X→ℝ)(c:ℝ→X)(hc0:c 0=0)
    (hF:ContDiffAt ℝ 3 F 0)(hc:ContDiffAt ℝ 3 c 0)
    (hFirst:iteratedFDeriv ℝ 1 F 0=0)
    (hSecond:∀u:Fin 2→X,
      ((u 0=iteratedFDeriv ℝ 1 c 0 (fun _=>1)∧u 1=iteratedFDeriv ℝ 2 c 0 (fun _=>1))∨
      (u 1=iteratedFDeriv ℝ 1 c 0 (fun _=>1)∧u 0=iteratedFDeriv ℝ 2 c 0 (fun _=>1)))→
      iteratedFDeriv ℝ 2 F 0 u=0):
    iteratedFDeriv ℝ 3 (F∘c) 0 (fun _=>1)=
      iteratedFDeriv ℝ 3 F 0 (fun _=>iteratedFDeriv ℝ 1 c 0 (fun _=>1)):=by
  have hF':ContDiffAt ℝ 3 F (c 0):=by rwa [hc0]
  rw [iteratedFDeriv_comp hF' hc (by decide)]
  unfold FormalMultilinearSeries.taylorComp
  simp only [ContinuousMultilinearMap.sum_apply,FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  rw [Finset.sum_eq_single (OrderedFinpartition.atomic 3)]
  · simp only [ftaylorSeries,hc0]
    rfl
  · intro p _ hp
    have hPos:0<p.length:=p.length_pos (by norm_num)
    have hLe:p.length≤3:=p.length_le
    have hn:p.length≠3:=fun h=>hp (rawTopNativeCubicPartitionAtomic432 p h)
    have hCases:p.length=1∨p.length=2:=by omega
    rcases p with ⟨l,s,hs,emb,hem,hmono,hdis,hcov⟩
    rcases hCases with h|h <;> change l=_ at h <;> subst l
    · simp [ftaylorSeries,hc0,hFirst]
    · have hm:∑i:Fin 2,s i=3:=rawTopNativePartitionPartMass432 ⟨2,s,hs,emb,hem,hmono,hdis,hcov⟩
      rw [Fin.sum_univ_two] at hm
      have h0:=hs 0
      have h1:=hs 1
      have hpair:(s 0=1∧s 1=2)∨(s 0=2∧s 1=1):=by omega
      simp only [ftaylorSeries,hc0]
      apply hSecond
      rcases hpair with hpair|hpair
      · left
        constructor
        · change iteratedFDeriv ℝ (s 0) c 0 (fun _=>1)=iteratedFDeriv ℝ 1 c 0 (fun _=>1)
          rw [hpair.1]
        · change iteratedFDeriv ℝ (s 1) c 0 (fun _=>1)=iteratedFDeriv ℝ 2 c 0 (fun _=>1)
          rw [hpair.2]
      · right
        constructor
        · change iteratedFDeriv ℝ (s 1) c 0 (fun _=>1)=iteratedFDeriv ℝ 1 c 0 (fun _=>1)
          rw [hpair.2]
        · change iteratedFDeriv ℝ (s 0) c 0 (fun _=>1)=iteratedFDeriv ℝ 2 c 0 (fun _=>1)
          rw [hpair.1]
  · simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicStationaryComposition432
