import ActualOldRegisteredMismatchGaugeCovariance432

/-! Actual complete physical Gram block covariance, with the full
fine/noise plus true complement row roster. A single actual 3×3
orthogonal color contraction in each row cancels, not a selected
matrix approximation. -/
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
local notation "gf"=>fun x:Site N.val=>g(physicalParent (m:=M.val) step.L x)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v
  (actualOldLocalGaugeField432 gf U) (actualOldLocalGaugeField432 gf Ubar)
  (actualOldLocalGaugeField432 g W) (actualOldLocalGaugeField432 g Q) R


theorem actualOldRegisteredGramMBlockGauge432(q q':C)(k l:Fin 2):
    (fun a b=>(Y.Mᵀ*Y.M) (q,k,a) (q',l,b))=
      Ad(g q.1)*(fun a b=>(X.Mᵀ*X.M) (q,k,a) (q',l,b))*(Ad(g q'.1))ᵀ:=by
  let A0:=fun p:ActualOldGaugeRowLabel432 N M=>fun a b=>X.M (actualOldGaugeRowIndex432 p a) (q,k,b)
  let B0:=fun p:ActualOldGaugeRowLabel432 N M=>fun a b=>X.M (actualOldGaugeRowIndex432 p a) (q',l,b)
  let A1:=fun p:ActualOldGaugeRowLabel432 N M=>fun a b=>Y.M (actualOldGaugeRowIndex432 p a) (q,k,b)
  let B1:=fun p:ActualOldGaugeRowLabel432 N M=>fun a b=>Y.M (actualOldGaugeRowIndex432 p a) (q',l,b)
  have h:∀p,(A1 p)ᵀ*B1 p=Ad(g q.1)*((A0 p)ᵀ*B0 p)*(Ad(g q'.1))ᵀ:=by
    intro p
    change (A1 p)ᵀ*B1 p=_
    have ha:=actualOldActualMBlockGauge432 steps step row hNM v U Ubar W Q R g p q k
    have hb:=actualOldActualMBlockGauge432 steps step row hNM v U Ubar W Q R g p q' l
    change A1 p=_ at ha
    change B1 p=_ at hb
    rw [ha,hb,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    rw [show (Ad(g q.1)*(A0 p)ᵀ*(actualOldGaugeRowRotation432 step g p)ᵀ)*
      (actualOldGaugeRowRotation432 step g p*B0 p*(Ad(g q'.1))ᵀ)=
      Ad(g q.1)*(A0 p)ᵀ*((actualOldGaugeRowRotation432 step g p)ᵀ*
        actualOldGaugeRowRotation432 step g p)*B0 p*(Ad(g q'.1))ᵀ by noncomm_ring]
    rw [actualOldGaugeRowRotationOrth432,mul_one]
    noncomm_ring
  have hs:∑p,(A1 p)ᵀ*B1 p=Ad(g q.1)*(∑p,(A0 p)ᵀ*B0 p)*(Ad(g q'.1))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun p _=>h p)
  convert hs using 1 <;> ext a b <;>
    simp [A0,A1,B0,B1,Matrix.mul_apply,actualOldGaugeRowIndexSum432,Finset.sum_apply,Matrix.transpose_apply]

theorem actualOldRegisteredGramNBlockGauge432(q q':C)(k l:Fin 2):
    (fun a b=>(Y.Nᵀ*Y.N) (q,k,a) (q',l,b))=
      Ad(g q.1)*(fun a b=>(X.Nᵀ*X.N) (q,k,a) (q',l,b))*(Ad(g q'.1))ᵀ:=by
  let A0:=fun p:Site M.val×HistComplement=>fun a b=>X.N (p.1,p.2,a) (q,k,b)
  let B0:=fun p:Site M.val×HistComplement=>fun a b=>X.N (p.1,p.2,a) (q',l,b)
  let A1:=fun p:Site M.val×HistComplement=>fun a b=>Y.N (p.1,p.2,a) (q,k,b)
  let B1:=fun p:Site M.val×HistComplement=>fun a b=>Y.N (p.1,p.2,a) (q',l,b)
  have h:∀p,(A1 p)ᵀ*B1 p=Ad(g q.1)*((A0 p)ᵀ*B0 p)*(Ad(g q'.1))ᵀ:=by
    intro p
    have ha:=actualOldRegisteredNGaugeColor432 steps step row v U Ubar W Q R g p.1 p.2 q k
    have hb:=actualOldRegisteredNGaugeColor432 steps step row v U Ubar W Q R g p.1 p.2 q' l
    change A1 p=_ at ha
    change B1 p=_ at hb
    rw [ha,hb,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    rw [show (Ad(g q.1)*(A0 p)ᵀ*(Ad(g p.1))ᵀ)*
      (Ad(g p.1)*B0 p*(Ad(g q'.1))ᵀ)=
      Ad(g q.1)*(A0 p)ᵀ*((Ad(g p.1))ᵀ*Ad(g p.1))*B0 p*(Ad(g q'.1))ᵀ by noncomm_ring]
    rw [actualOldNativeAdjointRealLeft432,mul_one]
    noncomm_ring
  have hs:∑p,(A1 p)ᵀ*B1 p=Ad(g q.1)*(∑p,(A0 p)ᵀ*B0 p)*(Ad(g q'.1))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun p _=>h p)
  convert hs using 1 <;> ext a b <;>
    simp [A0,A1,B0,B1,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_apply,Matrix.transpose_apply]

theorem actualOldRegisteredDefectGaugeColor432(q q':C)(k l:Fin 2):
    (fun a b=>defectMatrix Y.eval (q,k,a) (q',l,b))=
      Ad(g q.1)*(fun a b=>defectMatrix X.eval (q,k,a) (q',l,b))*(Ad(g q'.1))ᵀ:=by
  classical
  have hM:=actualOldRegisteredGramMBlockGauge432 steps step row hNM v U Ubar W Q R g q q' k l
  have hN:=actualOldRegisteredGramNBlockGauge432 steps step row v U Ubar W Q R g q q' k l
  let I0:Matrix (Fin 3) (Fin 3) ℝ:=fun a b=>(1:Matrix (CC C) (CC C) ℝ) (q,k,a) (q',l,b)
  have hId:I0=Ad(g q.1)*I0*(Ad(g q'.1))ᵀ:=by
    by_cases he:q=q'∧k=l
    · obtain ⟨rfl,rfl⟩:=he
      have hi:I0=1:=by ext a b;simp [I0,Matrix.one_apply]
      rw [hi,mul_one,actualOldNativeAdjointRealRight432]
    · have hi:I0=0:=by ext a b;simp [I0,Matrix.one_apply,he]
      simp [hi]
  change I0-(fun a b=>(Y.Mᵀ*Y.M) (q,k,a) (q',l,b))-
    (fun a b=>(Y.Nᵀ*Y.N) (q,k,a) (q',l,b))=
      Ad(g q.1)*(I0-(fun a b=>(X.Mᵀ*X.M) (q,k,a) (q',l,b))-
      (fun a b=>(X.Nᵀ*X.N) (q,k,a) (q',l,b)))*(Ad(g q'.1))ᵀ
  rw [hM,hN]
  conv_lhs=>rw [hId]
  noncomm_ring

end
end Step17Source.Occupied.Marked
