import ActualOldNativeMnUniformFourierReceipt432
import ActualOldNativeModifiedHinvReality432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldNativeMatProductEntryDifferentiable432 {I K A:Type}[Fintype K]
    (F:HistMomentum→Matrix I K ℂ)(G:HistMomentum→Matrix K A ℂ)(p:HistMomentum)
    (hF:∀i j,DifferentiableAt ℂ (fun q=>F q i j) p)
    (hG:∀i j,DifferentiableAt ℂ (fun q=>G q i j) p)
    (i:I)(j:A):
    DifferentiableAt ℂ (fun q=>(F q*G q) i j) p:=by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum (fun k _=>(hF i k).mul (hG k j))
theorem actualOldNativeNProductDifferentiable432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)
    (hJ:∀i j,DifferentiableAt ℂ (fun q=>actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot q i j) p)
    (hJneg:∀i j,DifferentiableAt ℂ (fun q=>actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot q i j) (-p))
    (hK:∀i j,DifferentiableAt ℂ (fun q=>actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout q i j) p)
    (hC:∀i j,DifferentiableAt ℂ (fun q=>actualOrdinaryC3root S step row q i j) p)
    (a:HistComplement)(b:HistDoubledTwo):
    DifferentiableAt ℂ (fun q=>actualOrdinaryN S step row q a b) p:=by
  let O:=actualOrdinaryPoleStep S step
  let J:=actualJSymbol O row.σout row.cdout row.outRoot
  let K:=actualModifiedHinv O row.σout
  let A:=actualOrdinaryC3root S step row
  let E:=histDnext 2
  let Jd:=actualComplexSymbolDual J
  have hJd:∀i j,DifferentiableAt ℂ (fun q=>Jd q i j) p:=fun i j=>
    (hJneg j i).comp p differentiableAt_id.neg
  have hE:∀i j,DifferentiableAt ℂ (fun q=>E q i j) p:=fun i j=>
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (actualHistDnextAnalyticAt432 2 p) i) j).differentiableAt
  cases a with
  | inl a=>
    change DifferentiableAt ℂ (fun q=>(1:Matrix HistDoubledTwo HistDoubledTwo ℂ) a b-(J q*K q*Jd q) a b) p
    exact (differentiableAt_const _).sub
      (actualOldNativeMatProductEntryDifferentiable432 _ _ p
        (actualOldNativeMatProductEntryDifferentiable432 J K p hJ hK) hJd a b)
  | inr a=>
    change DifferentiableAt ℂ (fun q=>(A q*E q*K q*Jd q) a b) p
    exact actualOldNativeMatProductEntryDifferentiable432 _ _ p
      (actualOldNativeMatProductEntryDifferentiable432 _ K p
        (actualOldNativeMatProductEntryDifferentiable432 A E p hC hE) hK) hJd a b
theorem actualOldNativeNProductEntry432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(J K E A:ℝ)(hJ:0≤J)(hK:0≤K)(hE:0≤E)(hA:0≤A)
    (hJo:∀i j,‖actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot p i j‖≤J)
    (hJneg:∀i j,‖actualJSymbol (actualOrdinaryPoleStep S step) row.σout row.cdout row.outRoot (-p) i j‖≤J)
    (hKi:∀i j,‖actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p i j‖≤K)
    (hD:∀i j,‖histDnext 2 p i j‖≤E)
    (hC:∀i j,‖actualOrdinaryC3root S step row p i j‖≤A)
    (a:HistComplement)(b:HistDoubledTwo):
    ‖actualOrdinaryN S step row p a b‖≤1+36*J^2*K+144*A*E*K*J:=by
  let O:=actualOrdinaryPoleStep S step
  let Jo:=actualJSymbol O row.σout row.cdout row.outRoot p
  let Jd:=actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p
  let H:=actualModifiedHinv O row.σout p
  let C:=actualOrdinaryC3root S step row p
  let d:=histDnext 2 p
  have hJd:∀i j,‖Jd i j‖≤J:=fun i j=>hJneg j i
  have h6:Fintype.card HistTwo=6:=by decide
  have h4:Fintype.card HistThree=4:=by decide
  cases a with
  | inl a=>
    have h1:=actualOldNativeMfMatMulEntryBound432 Jo H J K hJ hK hJo hKi
    have h2:=actualOldNativeMfMatMulEntryBound432 (Jo*H) Jd _ J (by positivity) hJ h1 hJd a b
    rw [h6] at h2
    have hI:‖(1:Matrix HistDoubledTwo HistDoubledTwo ℂ) a b‖≤1:=by by_cases h:a=b <;> simp [Matrix.one_apply,h]
    change ‖((1:Matrix HistDoubledTwo HistDoubledTwo ℂ)-Jo*H*Jd) a b‖≤_
    rw [Matrix.sub_apply]
    apply (norm_sub_le _ _).trans
    have h3:=add_le_add hI h2
    push_cast at h3
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA hE) hK) hJ]
  | inr a=>
    have h1:=actualOldNativeMfMatMulEntryBound432 C d A E hA hE hC hD
    have h2:=actualOldNativeMfMatMulEntryBound432 (C*d) H _ K (by positivity) hK h1 hKi
    have h3:=actualOldNativeMfMatMulEntryBound432 (C*d*H) Jd _ J (by positivity) hJ h2 hJd a b
    rw [h4,h6] at h3
    push_cast at h3
    change ‖(C*d*H*Jd) a b‖≤_
    nlinarith [mul_nonneg (sq_nonneg J) hK]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNProductDifferentiable432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNProductEntry432
