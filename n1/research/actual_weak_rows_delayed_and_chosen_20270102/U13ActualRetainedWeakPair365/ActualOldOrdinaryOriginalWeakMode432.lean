import ActualOldOrdinaryOriginalDirectMismatch432
import ActualOldOrdinaryOriginalCommonRoot432
import ActualOldOrdinaryOriginalFreePathMomentBoth432
/-! Actual signed direct End mode: keep the original read or its
literal U−V mismatch before any norm. The actual local relative
weak condition is restricted to the stored reads of that path. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryOriginalDirectWeakMode432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (y:Fin 4→ZMod M)(x:Fin 4→ZMod N)(j k:Fin 4)(particle b:Bool)(μ:Fin 4)
    (d:LiftVector)(c e:Fin 3)(m:Bool):ℂ:=
  actualOldOrdinaryOriginalFreeDirectColor432 N M s tail A cut y x j k particle b μ d c e-
    (if m then actualOldOrdinaryOriginalFreeDirectColor432 N M s tail B cut y x j k particle b μ d c e else 0)

def actualOldOrdinaryOriginalEndReadList432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (y:Fin 4→ZMod M)(x:Fin 4→ZMod N)(k:Fin 4)(particle:Bool)(d:LiftVector):
    List ((Fin 4→ZMod N)×Fin 4):=
  actualOldOrdinaryOriginalReadList432 N
    (if particle then actualOldOrdinaryOriginalSmoothRoot432 N M s.L y else x)
    (canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L
      (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k).1 d particle))

theorem actualOldOrdinaryOriginalDirectWeakModeBound432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (y:Fin 4→ZMod M)(x:Fin 4→ZMod N)(j k:Fin 4)(particle b:Bool)(μ:Fin 4)
    (d:LiftVector)(c e:Fin 3)(m:Bool)(δ R S:ℝ)(hδ:0≤δ)(hR:0≤R)(hS:1≤S)
    (hLen:(actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L
      (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k).1 d particle):ℝ)≤R*S)
    (h:∀e∈actualOldOrdinaryOriginalEndReadList432 N M s y x k particle d,
      actualOldNativeRelativeChord432 (A e) (B e)≤δ):
    ‖actualOldOrdinaryOriginalDirectWeakMode432 N M s tail A B cut y x j k particle b μ d c e m‖≤
      ‖actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k)‖*
      (if m then 2*δ*R else 1)*S:=by
  let C:=‖actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k)‖
  cases m
  · unfold actualOldOrdinaryOriginalDirectWeakMode432
    simp only [Bool.false_eq_true,if_false,sub_zero,mul_one]
    exact (actualOldOrdinaryOriginalFreeDirectColorNorm432 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
      (le_mul_of_one_le_right (norm_nonneg _) hS)
  · unfold actualOldOrdinaryOriginalDirectWeakMode432
    simp only [if_true]
    apply (actualOldOrdinaryOriginalDirectMismatchWeak432 N M s tail A B cut y x j k particle b μ d c e δ hδ h).trans
    change C*(2*δ*_)≤C*(2*δ*R)*S
    calc
      _≤C*(2*δ*(R*S)):=by gcongr
      _=_:=by ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalDirectWeakModeBound432
