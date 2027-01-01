import Step05ActualNativeImplicitFirstPrice432
import Step05ActualNativeLocalOccurrencePullback432
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! One genuine higher implicit derivative step. Faa di Bruno's
single block is exactly the highest ψ derivative times the true
vertical derivative of Y; every remaining block has smaller order.
The norm lower bound of that actual vertical derivative pays the
highest jet. Constants use only order-k finite partitions, not the
ambient roster or dimension. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter OrderedFinpartition
open scoped BigOperators Topology ContDiff
set_option maxHeartbeats 1800000
variable {E Z:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup Z][NormedSpace ℝ Z]

theorem rawTopNativeImplicitGraphHigherRead432(ψ:E→Z)(x:E)(k:ℕ)(hk:2≤k)(hψ:ContDiffAt ℝ k ψ x)
    (v:Fin k→E):
    iteratedFDeriv ℝ k (fun a:E=>(a,ψ a)) x v=(0,iteratedFDeriv ℝ k ψ x v):=by
  change iteratedFDeriv ℝ k (fun a:E=>(id a,ψ a)) x v=_
  rw [iteratedFDeriv_prodMk contDiff_id.contDiffAt hψ le_rfl]
  change (iteratedFDeriv ℝ k id x v,iteratedFDeriv ℝ k ψ x v)=_
  have hc:iteratedFDeriv ℝ k (id:E→E) x=0:=by
    have h:=show ∃j:ℕ,k=j+1∧0<j by exact ⟨k-1,by omega,by omega⟩
    obtain ⟨j,rfl,hj⟩:=h
    -- The first derivative of id is constant, so all positive further jets vanish.
    apply ContinuousMultilinearMap.ext
    intro w
    rw [iteratedFDeriv_succ_apply_right]
    simp only [fderiv_id,iteratedFDeriv_const_of_ne hj.ne',Pi.zero_apply,ContinuousMultilinearMap.zero_apply,ContinuousLinearMap.zero_apply]
  rw [hc]
  rfl

theorem rawTopNativeImplicitHigherStep432(Y:E×Z→Z)(ψ:E→Z)(x:E)(k:ℕ)(hk:2≤k)
    (hψ:ContDiffAt ℝ k ψ x)(hY:ContDiffAt ℝ k Y (x,ψ x))
    (hEq:(fun a=>Y (a,ψ a))=ᶠ[𝓝 x] (fun _=>0))
    (C H B:ℝ)(hC:0≤C)(hH:0≤H)(hB:1≤B)
    (hYcap:∀j:ℕ,1≤j→j≤k→‖iteratedFDeriv ℝ j Y (x,ψ x)‖≤C)
    (hPrev:∀j:ℕ,1≤j→j<k→‖iteratedFDeriv ℝ j (fun a:E=>(a,ψ a)) x‖≤B)
    (hLower:∀z:Z,‖z‖≤H*‖fderiv ℝ Y (x,ψ x) (0,z)‖):
    ‖iteratedFDeriv ℝ k ψ x‖≤H*((Fintype.card (OrderedFinpartition k):ℝ)*C*B^k):=by
  classical
  let W:=fun a:E=>(a,ψ a)
  let c0:=rawTopNativeImplicitOnePart432 k (by omega)
  let term:=fun c:OrderedFinpartition k=> c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length Y (W x)) (fun i=>iteratedFDeriv ℝ (c.partSize i) W x)
  let R:=∑c∈Finset.univ.erase c0,term c
  have hW:ContDiffAt ℝ k W x:=contDiff_id.contDiffAt.prodMk hψ
  have hComp:iteratedFDeriv ℝ k (Y∘W) x=∑c:OrderedFinpartition k,term c:=by
    rw [iteratedFDeriv_comp (f:=W) (g:=Y) (x:=x) hY hW le_rfl]
    rfl
  have hZero:iteratedFDeriv ℝ k (Y∘W) x=0:=by
    have hh:(Y∘W)=ᶠ[𝓝 x] (fun _=>0):=hEq
    rw [(hh.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds,iteratedFDeriv_const_of_ne (by omega : k≠0)]
    rfl
  have hSum:term c0+R=0:=by
    rw [add_comm,show R+term c0=∑c:OrderedFinpartition k,term c from
      Finset.sum_erase_add _ _ (Finset.mem_univ c0)]
    exact hComp.symm.trans hZero
  have hR:‖R‖≤(Fintype.card (OrderedFinpartition k):ℝ)*C*B^k:=by
    unfold R
    refine (norm_sum_le _ _).trans ?_
    have ht(c:OrderedFinpartition k)(hc:c∈Finset.univ.erase c0):‖term c‖≤C*B^k:=by
      have hlen:1<c.length:=by
        have hp:=c.length_pos (by omega : 0<k)
        by_contra! h
        have he:c.length=1:=by omega
        exact (Finset.mem_erase.mp hc).1 (rawTopNativeImplicitOnePartUnique432 k (by omega) c he)
      refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
      have hprod:(∏i:Fin c.length,‖iteratedFDeriv ℝ (c.partSize i) W x‖)≤B^k:=by
        calc
          _≤∏i:Fin c.length,B:=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>
            hPrev _ (c.partSize_pos i) (rawTopNativeImplicitOtherPartSmaller432 k (by omega) c hlen i))
          _=B^c.length:=by simp
          _≤B^k:=pow_le_pow_right₀ hB c.length_le
      exact mul_le_mul (hYcap _ (by omega) c.length_le) hprod (by positivity) hC
    calc
      _≤∑c∈Finset.univ.erase c0,C*B^k:=Finset.sum_le_sum ht
      _≤∑c:OrderedFinpartition k,C*B^k:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>by positivity)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hTerm:term c0 v=fderiv ℝ Y (x,ψ x) (0,iteratedFDeriv ℝ k ψ x v):=by
    unfold term c0 rawTopNativeImplicitOnePart432
    rw [OrderedFinpartition.compAlongOrderFinpartition_apply,iteratedFDeriv_one_apply]
    change fderiv ℝ Y (x,ψ x) (iteratedFDeriv ℝ k W x v)=_
    rw [rawTopNativeImplicitGraphHigherRead432 ψ x k hk hψ v]
  have hEq':term c0 v=-(R v):=by
    have h:=congrArg (fun T:E [×k]→L[ℝ] Z=>T v) hSum
    simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_right (by rw [add_comm];exact h)
  calc
    _≤H*‖fderiv ℝ Y (x,ψ x) (0,iteratedFDeriv ℝ k ψ x v)‖:=hLower _
    _=H*‖R v‖:=by rw [←hTerm,hEq',norm_neg]
    _≤H*(‖R‖*∏j:Fin k,‖v j‖):=mul_le_mul_of_nonneg_left (R.le_opNorm v) hH
    _≤H*(((Fintype.card (OrderedFinpartition k):ℝ)*C*B^k)*∏j:Fin k,‖v j‖):=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (by positivity)) hH
    _=_:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeImplicitHigherStep432
