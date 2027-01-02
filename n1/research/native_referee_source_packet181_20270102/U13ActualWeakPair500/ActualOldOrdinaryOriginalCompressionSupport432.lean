import ActualOldOrdinaryOriginalCompressionShapes432
import ActualOldOrdinaryOriginalPhysicalLeafEndpoints432
import ActualOldOrdinaryOriginalReserveCompose432
/-! Original AF/AG support and exact rate reserve in the same
fine/compressed physical geometry. Native literal chiral row
case split, not a separately fitted compression. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
set_option maxHeartbeats 1300000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryOriginalAFEndpoint432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (L:ℕ)(z:ℂ)
    (hS:actualOldOrdinaryPathEndpointSupport432 S Prod.fst (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1)):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalColorAF432 S z)
      (actualOldOrdinaryOriginalContourFineSite432 N M L) Prod.fst:=by
  intro i j p hp μ
  cases i with
  | inl f=>
    have h:f.val=j:=by by_contra hn;apply hp;simp [actualOldOrdinaryOriginalColorAF432,hn]
    subst j
    simp [actualOldOrdinaryOriginalColorAF432,actualOldOrdinaryOriginalContourFineSite432]
  | inr g=>
    have hs:S.adj.coeff g.val j p≠0:=by intro h;apply hp;simp [actualOldOrdinaryOriginalColorAF432,h]
    exact actualOldOrdinaryPathEndpointAdj432 S Prod.fst (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1) hS g.val j p hs μ

theorem actualOldOrdinaryOriginalAGEndpoint432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (L:ℕ)(z:ℂ)
    (hS:actualOldOrdinaryPathEndpointSupport432 S Prod.fst (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1)):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalColorAG432 S z)
      (actualOldOrdinaryOriginalContourFineSite432 N M L) (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1):=by
  intro i j p hp μ
  cases i with
  | inl f=>
    have hs:S.coeff f.val j p≠0:=by intro h;apply hp;simp [actualOldOrdinaryOriginalColorAG432,h]
    exact hS f.val j p hs μ
  | inr g=>
    have h:g.val=j:=by by_contra hn;apply hp;simp [actualOldOrdinaryOriginalColorAG432,hn]
    subst j
    simp [actualOldOrdinaryOriginalColorAG432,actualOldOrdinaryOriginalContourFineSite432]

def actualOldOrdinaryOriginalAFReserve432{a:ℝ}
    {S S':ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read}
    (h:ActualOldOrdinaryOriginalPathReserve432 a S S')(z:ℂ):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalColorAF432 S z) (actualOldOrdinaryOriginalColorAF432 S' z) where
  equiv i j:=match i with | .inl _=>Equiv.refl _ | .inr g=>h.adj.equiv g.val j
  coeff_eq i j p:=by cases i with
    | inl _=>rfl
    | inr g=>exact congrArg (fun B=>Complex.exp (z/2)•B) (h.adj.coeff_eq g.val j p)
  lift_eq i j p:=by cases i with | inl _=>rfl | inr g=>exact h.adj.lift_eq g.val j p
  reads_eq i j p:=by cases i with | inl _=>rfl | inr g=>exact h.adj.reads_eq g.val j p
  reserve i j p:=by cases i with
    | inl f=>simp [actualOldOrdinaryOriginalColorAF432,actualOldOrdinaryReserveLiftLength432,actualOrdinaryEllCoverLength432]
    | inr g=>exact h.adj.reserve g.val j p

def actualOldOrdinaryOriginalAGReserve432{a:ℝ}
    {S S':ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read}
    (h:ActualOldOrdinaryOriginalPathReserve432 a S S')(z:ℂ):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalColorAG432 S z) (actualOldOrdinaryOriginalColorAG432 S' z) where
  equiv i j:=match i with | .inl f=>h.equiv f.val j | .inr _=>Equiv.refl _
  coeff_eq i j p:=by cases i with
    | inl f=>exact congrArg (fun B=>Complex.exp (z/2)•B) (h.coeff_eq f.val j p)
    | inr _=>rfl
  lift_eq i j p:=by cases i with | inl f=>exact h.lift_eq f.val j p | inr _=>rfl
  reads_eq i j p:=by cases i with | inl f=>exact h.reads_eq f.val j p | inr _=>rfl
  reserve i j p:=by cases i with
    | inl f=>exact h.reserve f.val j p
    | inr g=>simp [actualOldOrdinaryOriginalColorAG432,actualOldOrdinaryReserveLiftLength432,actualOrdinaryEllCoverLength432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAFEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAGEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAFReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAGReserve432
