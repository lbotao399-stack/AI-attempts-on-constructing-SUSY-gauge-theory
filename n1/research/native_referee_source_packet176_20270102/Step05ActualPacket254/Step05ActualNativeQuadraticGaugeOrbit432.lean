import Step05ActualNativeCubicPartition432
import Step05ActualNativeFiniteOrderLineCoefficient432
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Exact second derivative along a smooth orbit of a scalar with
zero first differential. All ordered Faà di Bruno pieces except
the actual atomic partition vanish by the literal first zero. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff Topology
open Filter OrderedFinpartition
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]

theorem rawTopNativeQuadraticPartitionAtomic432(p:OrderedFinpartition 2)(h:p.length=2):
    p=OrderedFinpartition.atomic 2:=by
  rcases p with ⟨l,s,hs,emb,hem,hmono,hdis,hcov⟩
  change l=2 at h
  subst l
  have hm:∑i:Fin 2,s i=2:=rawTopNativePartitionPartMass432 ⟨2,s,hs,emb,hem,hmono,hdis,hcov⟩
  rw [Fin.sum_univ_two] at hm
  have h0:=hs 0
  have h1:=hs 1
  have ha:s 0=1:=by omega
  have hb:s 1=1:=by omega
  have he:s=fun _=>1:=by funext i;fin_cases i <;> first | exact ha | exact hb
  subst s
  have h01:emb 0 0<emb 1 0:=by simpa using hmono (show (0:Fin 2)<1 by decide)
  have h01':(emb 0 0).val<(emb 1 0).val:=h01
  have h1':(emb 1 0).val<2:=(emb 1 0).isLt
  have h0:emb 0 0=0:=by apply Fin.ext;change (emb 0 0).val=0;omega
  have h1:emb 1 0=1:=by apply Fin.ext;change (emb 1 0).val=1;omega
  have hE:emb=fun i _=>i:=by
    funext i j
    have hj:j=0:=Subsingleton.elim _ _
    subst j
    fin_cases i <;> first | exact h0 | exact h1
  subst emb
  rfl

theorem rawTopNativeQuadraticStationaryComposition432(F:X→ℝ)(c:ℝ→X)(hc0:c 0=0)
    (hF:ContDiffAt ℝ 2 F 0)(hc:ContDiffAt ℝ 2 c 0)(hFirst:iteratedFDeriv ℝ 1 F 0=0):
    iteratedFDeriv ℝ 2 (F∘c) 0 (fun _=>1)=
      iteratedFDeriv ℝ 2 F 0 (fun _=>iteratedFDeriv ℝ 1 c 0 (fun _=>1)):=by
  have hF':ContDiffAt ℝ 2 F (c 0):=by rwa [hc0]
  rw [iteratedFDeriv_comp hF' hc (by decide)]
  unfold FormalMultilinearSeries.taylorComp
  simp only [ContinuousMultilinearMap.sum_apply,FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  rw [Finset.sum_eq_single (OrderedFinpartition.atomic 2)]
  · simp only [ftaylorSeries,hc0];rfl
  · intro p _ hp
    have hPos:0<p.length:=p.length_pos (by norm_num)
    have hLe:p.length≤2:=p.length_le
    have hn:p.length≠2:=fun h=>hp (rawTopNativeQuadraticPartitionAtomic432 p h)
    have h:p.length=1:=by omega
    rcases p with ⟨l,s,hs,emb,hem,hmono,hdis,hcov⟩
    change l=1 at h
    subst l
    simp [ftaylorSeries,hc0,hFirst]
  · simp

theorem rawTopNativeQuadraticGaugeOrbit432(F:X→ℝ)(c:ℝ→X)(v w:X)
    (hF:ContDiffAt ℝ 2 F 0)(hc:ContDiffAt ℝ 2 c 0)(hc0:c 0=0)
    (hc1:iteratedFDeriv ℝ 1 c 0 (fun _=>1)=w)(hFirst:iteratedFDeriv ℝ 1 F 0=0)
    (hOrbit:(F∘c)=ᶠ[𝓝 (0:ℝ)]fun s=>F (s•v)):
    iteratedFDeriv ℝ 2 F 0 (fun _=>w)=iteratedFDeriv ℝ 2 F 0 (fun _=>v):=by
  have h:=rawTopNativeQuadraticStationaryComposition432 F c hc0 hF hc hFirst
  rw [hc1] at h
  have he:iteratedFDeriv ℝ 2 (F∘c) 0=iteratedFDeriv ℝ 2 (fun s:ℝ=>F (s•v)) 0:=
    (hOrbit.iteratedFDeriv ℝ 2).eq_of_nhds
  rw [←h,he,rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F v 2 hF]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeQuadraticGaugeOrbit432
