import OriginalActualRepairCompatiblePairRebound851
import ActualOldNativeRawPairReverse432
/-! Actual old coarse-step expansion into L true fine stored steps,
including negative predecessor. The compatible repaired column field
pays 2 L d0 for each true coarse hop at the actual centered roots.
Literal original old centered coordinates; translated chart rebind separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
set_option maxHeartbeats 1400000
variable {N M:ℕ}[NeZero N][NeZero M]

def actualOldOrdinaryOriginalFineCoarseLift432(L:ℕ)(p:List Step):List Step:=p.flatMap (List.replicate L)

theorem actualOldOrdinaryOriginalReplicateReverse432(L:ℕ)(s:Step):
    reverseGaugeRoute (List.replicate L s)=List.replicate L (reverseStep s):=by
  induction L with
  | zero=>rfl
  | succ L ih=>rw [List.replicate_succ,reverseGaugeRoute,ih,←List.replicate_succ']

theorem actualOldOrdinaryOriginalCoarseStepEnd432(L:ℕ)(hL:0<L)(hNM:N=L*M)(x:Site M)(s:Step):
    endSigned (fineCenter L hL hNM x) (List.replicate L s)=fineCenter L hL hNM (stepEnd x s):=by
  cases s with
  | inl j=>exact fineCenterStraightEnd L hL hNM x j
  | inr j=>
    have he:=fineCenterStraightEnd L hL hNM (retreat x j) j
    rw [advance_retreat] at he
    have hh:=actualGaugeReverseEnd (fineCenter L hL hNM (retreat x j)) (List.replicate L (Sum.inl j))
    change endSigned (endSigned (fineCenter L hL hNM (retreat x j)) (List.replicate L (Sum.inl j))) _=_ at hh
    rw [show endSigned (fineCenter L hL hNM (retreat x j)) (List.replicate L (Sum.inl j))=fineCenter L hL hNM x from he,
      actualOldOrdinaryOriginalReplicateReverse432] at hh
    exact hh

theorem actualOldOrdinaryOriginalCoarseLiftEnd432(L:ℕ)(hL:0<L)(hNM:N=L*M)(x:Site M)(p:List Step):
    endSigned (fineCenter L hL hNM x) (actualOldOrdinaryOriginalFineCoarseLift432 L p)=fineCenter L hL hNM (endSigned x p):=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOldOrdinaryOriginalFineCoarseLift432,List.flatMap_cons,endSigned_append,endSigned]
    rw [actualOldOrdinaryOriginalCoarseStepEnd432 L hL hNM]
    exact ih _

theorem actualOldOrdinaryOriginalCompatibleCoarseStep432(L:ℕ)(hL:0<L)(hNM:N=L*M)(Ustar:Config M)(V:Config N)(g:Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:Site M,g (fineCenter L hL hNM v)=1)(x:Site M)(s:Step):
    chord (signedTransport (repairedFine L Ustar V g d0 χ) (fineCenter L hL hNM x)
      (List.replicate L s)*(stepUnit Ustar x s)⁻¹)≤2*(L:ℝ)*d0:=by
  cases s with
  | inl j=>exact repairedFineStraight L hL hNM Ustar V g d0 hd χ hχ x j hRoots
  | inr j=>
    let Q:=repairedFine L Ustar V g d0 χ
    have hp:=repairedFineStraight L hL hNM Ustar V g d0 hd χ hχ (retreat x j) j hRoots
    have he:=actualOldOrdinaryOriginalCoarseStepEnd432 L hL hNM (retreat x j) (Sum.inl j)
    simp only [stepEnd,advance_retreat] at he
    have hr:=actualOldNativeSignedReverseTransport432 Q (fineCenter L hL hNM (retreat x j)) (List.replicate L (.inl j))
    rw [he,actualOldOrdinaryOriginalReplicateReverse432] at hr
    simp only [reverseStep] at hr
    change chord (signedTransport Q (fineCenter L hL hNM x) (List.replicate L (.inr j))*((Ustar (retreat x j,j))⁻¹)⁻¹)≤_
    rw [hr,relativeChordInv]
    exact hp

theorem actualOldOrdinaryOriginalCompatibleCoarseWord432(L:ℕ)(hL:0<L)(hNM:N=L*M)(Ustar:Config M)(V:Config N)(g:Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:Site M,g (fineCenter L hL hNM v)=1)(x:Site M)(p:List Step):
    chord (signedTransport (repairedFine L Ustar V g d0 χ) (fineCenter L hL hNM x)
      (actualOldOrdinaryOriginalFineCoarseLift432 L p)*(signedTransport Ustar x p)⁻¹)≤2*(L:ℝ)*d0*(p.length:ℝ):=by
  induction p generalizing x with
  | nil=>
    simp only [actualOldOrdinaryOriginalFineCoarseLift432,List.flatMap_nil,signedTransport,inv_one,mul_one,List.length_nil,Nat.cast_zero,mul_zero]
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  | cons s p ih=>
    simp only [actualOldOrdinaryOriginalFineCoarseLift432,List.flatMap_cons,signedTransport_append,signedTransport,
      actualOldOrdinaryOriginalCoarseStepEnd432 L hL hNM,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (relativeChordMul _ _ _ _).trans
    have h₁:=actualOldOrdinaryOriginalCompatibleCoarseStep432 L hL hNM Ustar V g d0 hd χ hχ hRoots x s
    have h₂:=ih (stepEnd x s)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReplicateReverse432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCoarseStepEnd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCoarseLiftEnd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompatibleCoarseStep432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompatibleCoarseWord432
