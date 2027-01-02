import Step05ActualNativeTensorSubstInternalTail432
import Step05ActualNativeTensorZeroExtension432
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {R S I J C D W X Y:Type} [Fintype I][Fintype J][Fintype C][Fintype D][Fintype W]
  [DecidableEq I][DecidableEq J][PseudoMetricSpace X][PseudoMetricSpace Y]
variable {k:ℕ}
theorem rawTopNativeTensorSlotWindowFar432(e:W↪I)(r0:R→X)(i0:I→X)(r:R)(b:ℝ)
    (hFar:∀i:I,(∀w:W,e w≠i)→b≤dist (r0 r) (i0 i))
    (q:Fin k→I)(hq:q∉(Finset.univ:Finset (Fin k→W)).image (rawTopNativeTensorSlotEmbed432 e)):
    ∃s:Fin k,b≤dist (r0 r) (i0 (q s)):=by
  classical
  by_contra! hn
  have he(s:Fin k):∃w:W,e w=q s:=by
    by_contra! h
    exact (not_le_of_gt (hn s)) (hFar (q s) h)
  choose v hv using he
  exact hq (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,funext hv⟩)

theorem rawTopNativeTensorSubstitutionCrossWindow432(e:W↪I)(f:W↪J)
    (r0:R→X)(s0:S→Y)(i0:I→X)(j0:J→Y)
    (T:R→(Fin k→I)→ℝ)(U:S→(Fin k→J)→ℝ)(A:Matrix I C ℝ)(B:Matrix J D ℝ)
    (r:R)(s:S)(q:Fin k→C)(p:Fin k→D)(ρ H K b E:ℝ)(hρ:0≤ρ)(hK:0≤K)
    (hT:∑v:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r v≤H)
    (hU:∑v:Fin k→J,rawTopNativeTensorRootWeight432 s0 j0 ρ U s v≤H)
    (hA:∀i j,|A i j|≤K)(hB:∀i j,|B i j|≤K)
    (hFarT:∀i:I,(∀w:W,e w≠i)→b≤dist (r0 r) (i0 i))
    (hFarU:∀i:J,(∀w:W,f w≠i)→b≤dist (s0 s) (j0 i))
    (hE:∀v:Fin k→W,|T r (fun a=>e (v a))*∏a:Fin k,A (e (v a)) (q a)-
      U s (fun a=>f (v a))*∏a:Fin k,B (f (v a)) (p a)|≤E):
    |rawTopNativeTensorSubst432 T A r q-rawTopNativeTensorSubst432 U B s p|≤
      (Fintype.card (Fin k→W):ℝ)*E+2*(H*K^k*Real.exp (-ρ*b)):=by
  classical
  unfold rawTopNativeTensorSubst432
  rw [rawTopNativeFiniteWindowSplit432 (rawTopNativeTensorSlotEmbed432 e),rawTopNativeFiniteWindowSplit432 (rawTopNativeTensorSlotEmbed432 f)]
  let WT:Finset (Fin k→I):=Finset.univ\(Finset.univ.image (rawTopNativeTensorSlotEmbed432 e))
  let WU:Finset (Fin k→J):=Finset.univ\(Finset.univ.image (rawTopNativeTensorSlotEmbed432 f))
  have ht:=rawTopNativeTensorSubstInternalTail432 r0 i0 ρ H b K hρ hK T A r q WT hT
    (fun v hv=>rawTopNativeTensorSlotWindowFar432 e r0 i0 r b hFarT v (Finset.mem_sdiff.mp hv).2) hA
  have hu:=rawTopNativeTensorSubstInternalTail432 s0 j0 ρ H b K hρ hK U B s p WU hU
    (fun v hv=>rawTopNativeTensorSlotWindowFar432 f s0 j0 s b hFarU v (Finset.mem_sdiff.mp hv).2) hB
  have hm:|(∑v:Fin k→W,T r (fun a=>e (v a))*∏a:Fin k,A (e (v a)) (q a))-
      (∑v:Fin k→W,U s (fun a=>f (v a))*∏a:Fin k,B (f (v a)) (p a))|≤(Fintype.card (Fin k→W):ℝ)*E:=by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun v _=>hE v)).trans_eq (by simp))
  change |((∑v:Fin k→W,T r (fun a=>e (v a))*∏a:Fin k,A (e (v a)) (q a))+
      ∑v∈WT,T r v*∏a:Fin k,A (v a) (q a))-
      ((∑v:Fin k→W,U s (fun a=>f (v a))*∏a:Fin k,B (f (v a)) (p a))+
      ∑v∈WU,U s v*∏a:Fin k,B (v a) (p a))|≤_
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hm).1,(abs_le.mp ht).1,(abs_le.mp hu).2],
    by linarith [(abs_le.mp hm).2,(abs_le.mp ht).2,(abs_le.mp hu).1]⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorSlotWindowFar432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorSubstitutionCrossWindow432
