import ActualOldOrdinaryStationaryRootedEvalPrice432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
theorem actualOldOrdinaryStationaryLiftGradientCancel432(x:Site N)(φ:Site N→ℝ)(c:LiftVector→Fin 4→ℝ)
    (hAbs:∀j:Fin 4,Summable (fun d:LiftVector=>|c d j|))
    (hDiv:∀d:LiftVector,(∑j:Fin 4,(c (d-Pi.single j 1) j-c d j))=0):
    (∑j:Fin 4,∑'d:LiftVector,c d j*gradient φ (endSigned x (canonicalRoute d),j))=0:=by
  let y:=fun d:LiftVector=>endSigned x (canonicalRoute d)
  let P:=fun (j:Fin 4)(d:LiftVector)=>c (d-Pi.single j 1) j*φ (y d)
  let Q:=fun (j:Fin 4)(d:LiftVector)=>c d j*φ (y d)
  let K:=∑v:Site N,|φ v|
  have hφ(v:Site N):|φ v|≤K:=Finset.single_le_sum (fun i _=>abs_nonneg (φ i)) (Finset.mem_univ v)
  have hMul(g:LiftVector→ℝ)(hg:Summable (fun d=>|g d|))(v:LiftVector→Site N):Summable (fun d=>g d*φ (v d)):=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hg.mul_right K)
    intro d;rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ _) (abs_nonneg _)
  have hP(j:Fin 4):Summable (P j):=by
    have hh:Summable (fun d:LiftVector=>|c (d-Pi.single j 1) j|):=by
      simpa [Function.comp_def,sub_eq_add_neg] using ((Equiv.addRight (-(Pi.single j 1:LiftVector))).summable_iff.mpr (hAbs j))
    exact hMul _ hh y
  have hQ(j:Fin 4):Summable (Q j):=hMul _ (hAbs j) y
  have hA(j:Fin 4):Summable (fun d:LiftVector=>c d j*φ (advance (y d) j)):=hMul _ (hAbs j) _
  have hshift(j:Fin 4):(∑'d:LiftVector,c d j*φ (advance (y d) j))=∑'d:LiftVector,P j d:=by
    rw [←(Equiv.addRight (Pi.single j 1:LiftVector)).tsum_eq (P j)]
    apply tsum_congr;intro d
    change c d j*φ (advance (y d) j)=c (d+Pi.single j 1-Pi.single j 1) j*φ (y (d+Pi.single j 1))
    rw [add_sub_cancel_right]
    dsimp [y]
    rw [actualOldOrdinaryStationaryLiftEndpointAdvance432]
  calc
    _=∑j:Fin 4,((∑'d:LiftVector,P j d)-(∑'d:LiftVector,Q j d)):=by
      apply Finset.sum_congr rfl;intro j _
      change (∑'d:LiftVector,c d j*(φ (advance (y d) j)-φ (y d)))=_
      simp_rw [mul_sub]
      rw [(hA j).tsum_sub (hQ j),hshift]
    _=∑'d:LiftVector,∑j:Fin 4,(P j d-Q j d):=by
      rw [Summable.tsum_finsetSum (fun j _=>(hP j).sub (hQ j))]
      apply Finset.sum_congr rfl;intro j _;rw [(hP j).tsum_sub (hQ j)]
    _=0:=by
      have hz(d:LiftVector):∑j:Fin 4,(P j d-Q j d)=0:=by
        dsimp [P,Q]
        simp only [←sub_mul,←Finset.sum_mul,hDiv d,zero_mul]
      simp_rw [hz,tsum_zero]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryLiftGradientCancel432
