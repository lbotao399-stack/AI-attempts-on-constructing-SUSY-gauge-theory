import ActualPortHeatActualRosterFacts432
import ActualPortHeatPairedScalarWeight432
import Mathlib.Data.List.OfFn
/-! One actual paired roster gives both the physical trace-logcosh
weight and a fixed dimension-only power of two.  Its pair count is
not gauge dependent, since cfc(1)=1 and every actual P_j has trace2. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 950000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortHeatRosterSumGet432{α β:Type*}[AddCommMonoid β](L:List α)(f:α→β):
    (L.map f).sum=∑i:Fin L.length,f (L.get i):=by
  rw [←List.ofFn_getElem_eq_map L f,List.sum_ofFn]
  rfl
theorem actualPortHeatRosterProdGet432{α β:Type*}[CommMonoid β](L:List α)(f:α→β):
    (L.map f).prod=∏i:Fin L.length,f (L.get i):=by
  rw [←List.ofFn_getElem_eq_map L f,List.prod_ofFn]
  rfl

theorem actualPortHeatActualRosterScalar432(H:Op n)(hH:IsSelfAdjoint H)(htr:trace H=0)
    (L:List (ActualPortLabeledEigenPair432 n))
    (hP:∀p∈L,trace (actualPortHeatPairP432 (actualPortHeatActualPair432 p))=2)
    (hCFC:∀f:ℝ→ℝ,cfc f H=∑i:Fin L.length,(f (L.get i).1:ℂ) •
      actualPortHeatPairP432 (actualPortHeatActualPair432 (L.get i)))(s:ℝ):
    2*L.length=Fintype.card n ∧
      ((L.map fun p=>1+Real.exp (2*(s*p.1))).prod)=
      2^(Fintype.card n/2)*Real.exp ((trace (cfc (fun x:ℝ=>Real.log (Real.cosh (s*x))) H)).re/2):=by
  let P:Fin L.length→Op n:=fun i=>actualPortHeatPairP432 (actualPortHeatActualPair432 (L.get i))
  have hPi:∀i,trace (P i)=2:=fun i=>hP _ (List.get_mem L i)
  have hOne:=hCFC (fun _=>1)
  rw [cfc_const_one ℝ H] at hOne
  simp only [Complex.ofReal_one,one_smul] at hOne
  have hOne':(1:Op n)=∑i:Fin L.length,P i:=hOne
  have hcount:=congrArg trace hOne'
  rw [trace_one,trace_sum] at hcount
  simp only [hPi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hcount
  have hcount':2*L.length=Fintype.card n:=by
    have hh:L.length*2=Fintype.card n:=by
      exact_mod_cast (by simpa only [mul_comm] using hcount.symm :
        ((L.length:ℂ)*2=(Fintype.card n:ℂ)))
    omega
  refine ⟨hcount',?_⟩
  rw [actualPortHeatRosterProdGet432]
  have h:=actualPortHeatPairedScalarWeight432 H (fun i:Fin L.length=>(L.get i).1) P hCFC hPi hH htr s
  simp only [Fintype.card_fin] at h
  have he:L.length=Fintype.card n/2:=by omega
  simpa only [he] using h
end
end Paper
#print axioms Paper.actualPortHeatActualRosterScalar432
