import ActualOldRegisteredMismatchGaugeCoreUnified432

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
set_option maxHeartbeats 1000000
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


theorem actualOldColorGramBlock432
    (am bm a1 b1 dm em rm:Matrix (Fin 3) (Fin 3) ℝ)
    (hA:a1=rm*am*dmᵀ)(hB:b1=rm*bm*emᵀ)(hR:rmᵀ*rm=1):
    a1ᵀ*b1=dm*(amᵀ*bm)*emᵀ:=by
  rw [hA,hB,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _=dm*amᵀ*(rmᵀ*rm)*bm*emᵀ:=by noncomm_ring
    _=dm*(amᵀ*bm)*emᵀ:=by rw [hR,mul_one]; noncomm_ring

include hNM in
theorem actualOldRegisteredGramMBlockGauge432(q q':C)(k l:Fin 2):
    (Matrix.of (fun a b=>((Y).Mᵀ*(Y).M) (q,k,a) (q',l,b)))=
      Ad (g q.1)*(Matrix.of (fun a b=>((X).Mᵀ*(X).M) (q,k,a) (q',l,b)))*(Ad (g q'.1))ᵀ:=by
  let A0:=fun p:ActualOldGaugeRowLabel432 N M=>Matrix.of (fun a b=>(X).M (actualOldGaugeRowIndex432 p a) (q,k,b))
  let B0:=fun p:ActualOldGaugeRowLabel432 N M=>Matrix.of (fun a b=>(X).M (actualOldGaugeRowIndex432 p a) (q',l,b))
  let A1:=fun p:ActualOldGaugeRowLabel432 N M=>Matrix.of (fun a b=>(Y).M (actualOldGaugeRowIndex432 p a) (q,k,b))
  let B1:=fun p:ActualOldGaugeRowLabel432 N M=>Matrix.of (fun a b=>(Y).M (actualOldGaugeRowIndex432 p a) (q',l,b))
  have h:∀p,(A1 p)ᵀ*B1 p=Ad (g q.1)*((A0 p)ᵀ*B0 p)*(Ad (g q'.1))ᵀ:=by
    intro p
    change (A1 p)ᵀ*B1 p=_
    have ha:=actualOldActualMBlockGauge432 steps step row hNM v U Ubar W Q R g p q k
    have hb:=actualOldActualMBlockGauge432 steps step row hNM v U Ubar W Q R g p q' l
    change A1 p=_ at ha
    change B1 p=_ at hb
    exact actualOldColorGramBlock432 _ _ _ _ _ _ _ ha hb (actualOldGaugeRowRotationOrth432 step g p)
  have hs:∑p,(A1 p)ᵀ*B1 p=Ad (g q.1)*(∑p,(A0 p)ᵀ*B0 p)*(Ad (g q'.1))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun p _=>h p)
  have H1:Matrix.of (fun a b=>((Y).Mᵀ*(Y).M) (q,k,a) (q',l,b))=∑p,(A1 p)ᵀ*B1 p:=by
    ext a b
    simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,A1,B1]
    exact actualOldGaugeRowIndexSum432 _
  have H0:Matrix.of (fun a b=>((X).Mᵀ*(X).M) (q,k,a) (q',l,b))=∑p,(A0 p)ᵀ*B0 p:=by
    ext a b
    simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,A0,B0]
    exact actualOldGaugeRowIndexSum432 _
  rw [H1,H0]
  exact hs

theorem actualOldRegisteredGramNBlockGauge432(q q':C)(k l:Fin 2):
    (Matrix.of (fun a b=>((Y).Nᵀ*(Y).N) (q,k,a) (q',l,b)))=
      Ad (g q.1)*(Matrix.of (fun a b=>((X).Nᵀ*(X).N) (q,k,a) (q',l,b)))*(Ad (g q'.1))ᵀ:=by
  let A0:=fun p:Site M.val×HistComplement=>Matrix.of (fun a b=>(X).N (p.1,p.2,a) (q,k,b))
  let B0:=fun p:Site M.val×HistComplement=>Matrix.of (fun a b=>(X).N (p.1,p.2,a) (q',l,b))
  let A1:=fun p:Site M.val×HistComplement=>Matrix.of (fun a b=>(Y).N (p.1,p.2,a) (q,k,b))
  let B1:=fun p:Site M.val×HistComplement=>Matrix.of (fun a b=>(Y).N (p.1,p.2,a) (q',l,b))
  have h:∀p,(A1 p)ᵀ*B1 p=Ad (g q.1)*((A0 p)ᵀ*B0 p)*(Ad (g q'.1))ᵀ:=by
    intro p
    have ha:=actualOldRegisteredNGaugeColor432 steps step row v U Ubar W Q R g p.1 p.2 q k
    have hb:=actualOldRegisteredNGaugeColor432 steps step row v U Ubar W Q R g p.1 p.2 q' l
    change A1 p=_ at ha
    change B1 p=_ at hb
    exact actualOldColorGramBlock432 _ _ _ _ _ _ _ ha hb (actualOldNativeAdjointRealLeft432 (g p.1))
  have hs:∑p,(A1 p)ᵀ*B1 p=Ad (g q.1)*(∑p,(A0 p)ᵀ*B0 p)*(Ad (g q'.1))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun p _=>h p)
  have H1:Matrix.of (fun a b=>((Y).Nᵀ*(Y).N) (q,k,a) (q',l,b))=∑p,(A1 p)ᵀ*B1 p:=by
    ext a b
    simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,A1,B1,Fintype.sum_prod_type]
  have H0:Matrix.of (fun a b=>((X).Nᵀ*(X).N) (q,k,a) (q',l,b))=∑p,(A0 p)ᵀ*B0 p:=by
    ext a b
    simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,A0,B0,Fintype.sum_prod_type]
  rw [H1,H0]
  exact hs

include hNM in
theorem actualOldRegisteredDefectGaugeColor432(q q':C)(k l:Fin 2):
    (Matrix.of (fun a b=>defectMatrix (Y).eval (q,k,a) (q',l,b)))=
      Ad (g q.1)*(Matrix.of (fun a b=>defectMatrix (X).eval (q,k,a) (q',l,b)))*(Ad (g q'.1))ᵀ:=by
  classical
  have hM:=actualOldRegisteredGramMBlockGauge432 steps step row hNM v U Ubar W Q R g q q' k l
  have hN:=actualOldRegisteredGramNBlockGauge432 steps step row v U Ubar W Q R g q q' k l
  let I0:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of (fun a b=>(1:Matrix (CC C) (CC C) ℝ) (q,k,a) (q',l,b))
  have hId:I0=Ad (g q.1)*I0*(Ad (g q'.1))ᵀ:=by
    by_cases he:q=q'∧k=l
    · obtain ⟨rfl,rfl⟩:=he
      have hi:I0=1:=by ext a b;simp [I0,Matrix.one_apply]
      rw [hi,mul_one,actualOldNativeAdjointRealRight432]
    · have hi:I0=0:=by
        ext a b
        have hne:(q,k,a)≠(q',l,b):=by intro h; exact he ⟨congrArg Prod.fst h,congrArg (fun x=>x.2.1) h⟩
        simp only [I0,Matrix.of_apply,Matrix.one_apply,if_neg hne,Matrix.zero_apply]
      simp [hi]
  change I0-(Matrix.of (fun a b=>((Y).Mᵀ*(Y).M) (q,k,a) (q',l,b)))-
    (Matrix.of (fun a b=>((Y).Nᵀ*(Y).N) (q,k,a) (q',l,b)))=
      Ad (g q.1)*(I0-(Matrix.of (fun a b=>((X).Mᵀ*(X).M) (q,k,a) (q',l,b)))-
      (Matrix.of (fun a b=>((X).Nᵀ*(X).N) (q,k,a) (q',l,b))))*(Ad (g q'.1))ᵀ
  rw [hM,hN]
  conv_lhs=>rw [hId]
  noncomm_ring

end
end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldRegisteredGramMBlockGauge432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredGramNBlockGauge432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredDefectGaugeColor432
