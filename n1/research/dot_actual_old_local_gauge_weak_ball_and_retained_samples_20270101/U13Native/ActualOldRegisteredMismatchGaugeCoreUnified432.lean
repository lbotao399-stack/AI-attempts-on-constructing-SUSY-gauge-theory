import ActualOldRegisteredGaugeEAllColorsCoreUnified432

/-! Whole actual old physical mismatch and defect are color-block
covariant. Complete row sums run over the true six-row physical
indices, including both doubled fine/held face channels and N
complement input; no selected affine mask is inserted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S"=>actualOldDiagonalHistory432 steps
variable (hNM:N.val=step.L*M.val)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site M.val→SU2)
local notation "gf"=>fun x:Site N.val=>g (physicalParent (m:=M.val) step.L x)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v
  (actualOldLocalGaugeField432 gf U) (actualOldLocalGaugeField432 gf Ubar)
  (actualOldLocalGaugeField432 g W) (actualOldLocalGaugeField432 g Q) R

/-- The true noncolor input row labels, prior to the exact Fin3 color
coordinate. This simply reassociates products and the existing sum. -/
abbrev ActualOldGaugeRowLabel432 (N M:ℕ+):Type:=(RegisteredFace N.val×Fin 2)⊕RegisteredBond M.val

def actualOldGaugeRowIndex432(p:ActualOldGaugeRowLabel432 N M)(a:Fin 3):InputRow F B:=
  match p with
  | .inl (f,k)=>.inl (f,k,a)
  | .inr b=>.inr (b,a)

def actualOldGaugeRowRotation432(p:ActualOldGaugeRowLabel432 N M):Matrix (Fin 3) (Fin 3) ℝ:=
  match p with
  | .inl (f,_)=>Ad ((gf) f.1)
  | .inr b=>Ad (g b.1)

theorem actualOldGaugeRowIndexSum432(f:InputRow F B→ℝ):
    ∑i:InputRow F B,f i=∑p:ActualOldGaugeRowLabel432 N M,∑a:Fin 3,f (actualOldGaugeRowIndex432 p a):=by
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,actualOldGaugeRowIndex432]

include hNM in
theorem actualOldActualMBlockGauge432(p:ActualOldGaugeRowLabel432 N M)(q:C)(k:Fin 2):
    (Matrix.of (fun a b=>(Y).M (actualOldGaugeRowIndex432 p a) (q,k,b)))=
      (actualOldGaugeRowRotation432 step g p)*
      (Matrix.of (fun a b=>(X).M (actualOldGaugeRowIndex432 p a) (q,k,b)))*(Ad (g q.1))ᵀ:=by
  rcases p with ⟨f,j⟩|b
  · exact actualOldRegisteredMFGaugeColor432 steps step row hNM v U Ubar W Q R g f j q k
  · exact actualOldRegisteredMNGaugeColor432 steps step row v U Ubar W Q R g b q k

theorem actualOldActualEBlockGauge432(p:ActualOldGaugeRowLabel432 N M):
    (fun a=>eAll (Y).eval (actualOldGaugeRowIndex432 p a))=
      actualOldGaugeRowRotation432 step g p*ᵥ(fun a=>eAll (X).eval (actualOldGaugeRowIndex432 p a)):=by
  rcases p with ⟨f,j⟩|b
  · exact actualOldRegisteredFineGaugeVector432 steps step row v U Ubar W Q R g f j
  · exact actualOldRegisteredNoiseGaugeVector432 steps step row v U Ubar W Q R g b

theorem actualOldGaugeRowRotationOrth432(p:ActualOldGaugeRowLabel432 N M):
    (actualOldGaugeRowRotation432 step g p)ᵀ*actualOldGaugeRowRotation432 step g p=1:=by
  cases p <;> exact actualOldNativeAdjointRealLeft432 _

include hNM in
theorem actualOldRegisteredMismatchGaugeColor432(q:C)(k:Fin 2):
    (fun a=>((Y).Mᵀ*ᵥeAll (Y).eval) (q,k,a)-(Y).eval.coarse (q,k,a))=
    Ad (g q.1)*ᵥ(fun a=>((X).Mᵀ*ᵥeAll (X).eval) (q,k,a)-(X).eval.coarse (q,k,a)):=by
  let P0:=fun p:ActualOldGaugeRowLabel432 N M=>Matrix.of (fun a b=>(X).M (actualOldGaugeRowIndex432 p a) (q,k,b))
  let P1:=fun p:ActualOldGaugeRowLabel432 N M=>Matrix.of (fun a b=>(Y).M (actualOldGaugeRowIndex432 p a) (q,k,b))
  have htranspose:∀p,(P1 p)ᵀ=Ad (g q.1)*(P0 p)ᵀ*(actualOldGaugeRowRotation432 step g p)ᵀ:=by
    intro p
    have h:=congrArg Matrix.transpose (actualOldActualMBlockGauge432 steps step row hNM v U Ubar W Q R g p q k)
    simpa [P0,P1,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc] using h
  have hsum:=actualOldColorTransportSum432 (fun p=>(P0 p)ᵀ) (fun p=>(P1 p)ᵀ)
    (actualOldGaugeRowRotation432 step g) (Ad (g q.1))
    (fun p a=>eAll (X).eval (actualOldGaugeRowIndex432 p a))
    (fun p a=>eAll (Y).eval (actualOldGaugeRowIndex432 p a))
    htranspose (actualOldActualEBlockGauge432 steps step row v U Ubar W Q R g)
    (actualOldGaugeRowRotationOrth432 step g)
  have he:(fun a=>((Y).Mᵀ*ᵥeAll (Y).eval) (q,k,a))=
      Ad (g q.1)*ᵥ(fun a=>((X).Mᵀ*ᵥeAll (X).eval) (q,k,a)):=by
    funext a
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    simp_rw [actualOldGaugeRowIndexSum432]
    simpa only [P0,P1,Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.transpose_apply,Matrix.of_apply] using congrFun hsum a
  have hc:=actualOldRegisteredCoarseGaugeVector432 steps step row v U Ubar W Q R g q k
  change ((fun a=>((Y).Mᵀ*ᵥeAll (Y).eval) (q,k,a))-(fun a=>(Y).eval.coarse (q,k,a)))=_
  rw [he,hc,←Matrix.mulVec_sub]
  rfl

end
end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldGaugeRowIndexSum432
#print axioms Step17Source.Occupied.Marked.actualOldActualMBlockGauge432
#print axioms Step17Source.Occupied.Marked.actualOldActualEBlockGauge432
#print axioms Step17Source.Occupied.Marked.actualOldGaugeRowRotationOrth432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredMismatchGaugeColor432
