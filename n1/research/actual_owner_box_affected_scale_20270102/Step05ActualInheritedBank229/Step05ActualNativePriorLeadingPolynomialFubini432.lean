import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Exact finite-label/physical-slot/infinite-cover reindexing for
the original coefficient bank. Every physical summand is retained;
the supplied actual pointwise identity and absolute convergence
are the only analytic premises. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
set_option maxHeartbeats 250000
set_option maxRecDepth 2048

theorem rawTopNativePriorLeadingPolynomialFubini432{Q F C Z:Type}[Fintype Q][Fintype F][Fintype C]
    (a:Z→F→C→ℝ)(H:Q→(F×C)×Z→ℝ)(P:Q→ℝ)
    (hH:∀q,Summable (H q))
    (hA:∀z f c,a z f c=∑q:Q,H q ((f,c),z)*P q):
    (∑'z:Z,∑f:F,∑c:C,a z f c)=∑q:Q,(∑'p:(F×C)×Z,H q p)*P q:=by
  classical
  have hSlice(q:Q)(f:F)(c:C):Summable (fun z:Z=>H q ((f,c),z)) :=
    (hH q).comp_injective (i:=fun z:Z=>((f,c),z)) (fun x y h=>congrArg Prod.snd h)
  let D:=fun (q:Q)(z:Z)=>∑f:F,∑c:C,H q ((f,c),z)*P q
  have hD(q:Q):Summable (D q):=
    (hasSum_sum (s:=Finset.univ) (fun f _=>
      (hasSum_sum (s:=Finset.univ) (fun c _=>((hSlice q f c).mul_right (P q)).hasSum)).summable.hasSum)).summable
  have hLocal(z:Z):(∑f:F,∑c:C,a z f c)=∑q:Q,D q z:=by
    simp_rw [hA]
    calc
      _=∑f:F,∑q:Q,∑c:C,H q ((f,c),z)*P q:=by
        apply Finset.sum_congr rfl
        intro f _
        exact Finset.sum_comm
      _=∑q:Q,D q z:=Finset.sum_comm
  have hLabel(q:Q):(∑'z:Z,D q z)=(∑'p:(F×C)×Z,H q p)*P q:=by
    let G:=fun p:Z×(F×C)=>H q (p.2,p.1)
    have hs:Summable G:=(hH q).comp_injective (i:=fun p:Z×(F×C)=>(p.2,p.1))
      (fun x y h=>Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hSwap:(∑'p:Z×(F×C),G p)=∑'p:(F×C)×Z,H q p:=
      (Equiv.prodComm Z (F×C)).tsum_eq (H q)
    have hProd:(∑'z:Z,∑'p:F×C,G (z,p))=(∑'p:Z×(F×C),G p):=hs.tsum_prod.symm
    have hFin(z:Z):D q z=(∑'p:F×C,G (z,p))*P q:=by
      rw [tsum_fintype,Fintype.sum_prod_type,Finset.sum_mul]
      unfold D G
      simp_rw [Finset.sum_mul]
    calc
      _=∑'z:Z,(∑'p:F×C,G (z,p))*P q:=tsum_congr hFin
      _=(∑'z:Z,∑'p:F×C,G (z,p))*P q:=tsum_mul_right
      _=(∑'p:Z×(F×C),G p)*P q:=congrArg (fun x:ℝ=>x*P q) hProd
      _=(∑'p:(F×C)×Z,H q p)*P q:=congrArg (fun x:ℝ=>x*P q) hSwap
  calc
    _=∑'z:Z,∑q:Q,D q z:=tsum_congr hLocal
    _=∑q:Q,∑'z:Z,D q z:=Summable.tsum_finsetSum (fun q _=>hD q)
    _=_:=Finset.sum_congr rfl (fun q _=>hLabel q)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingPolynomialFubini432
