import ActualOldNativePhysicalPauliCopiedFine432
import ActualOldNativePhysicalPauliCopiedDQ432
/-! Exact physical original all-H raw A.L rows under one old Pauli
half-turn. All intermediate color sums retained, including true
fine contour ell and actual protected DQ success. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
local notation "s" => actualOldNativePhysicalPauliSign432
local notation "H" => ActualOldNativeAffineChannel432
local notation "PG" => actualOldNativePhysicalPauliField432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "R[" V "," W "]" => actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut
local notation "X[" V "," W "," h "]" => actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut h
local notation "G[" h "]" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Us[" V "," h "]" => actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
theorem actualOldNativePhysicalPauliRawFine432(j:Fin 3)(V W W':Config M.val)(h:H)
    (f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3)(q:ActualOldDirectCol432 N):
    R[PG j V,W'] (h,.inl (f,i,c)) q=s j c*s j q.2*R[V,W] (h,.inl (f,i,c)) q:=by
  unfold actualOldNativeAllChannelRawL432
  dsimp only
  by_cases hi:i=0
  · simp only [hi,if_true,actualOldNativePhysicalPauliCopiedDF432]
    ring
  · simp only [hi,if_false,actualOldNativePhysicalPauliCopiedDF432]
    have hEll:∀u:RegisteredFace N.val×Fin 3,(X[PG j V,W',h]).ell (f,c) u=
      s j c*s j u.2*(X[V,W,h]).ell (f,c) u:=fun u=>
        actualOldNativePhysicalPauliCopiedEll432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
          a b hδQ steps row v cut j V W W' h f u.1 c u.2
    simp_rw [hEll]
    have hh: (∑u:RegisteredFace N.val×Fin 3,
      (s j c*s j u.2*(X[V,W,h]).ell (f,c) u)*
        (s j u.2*s j q.2*actualOldNativeAllChannelPhysicalDF432 (step:=step) V h u.1 u.2 q))=
      (s j c*s j q.2)*∑u:RegisteredFace N.val×Fin 3,(X[V,W,h]).ell (f,c) u*
        actualOldNativeAllChannelPhysicalDF432 (step:=step) V h u.1 u.2 q:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      calc
        _=(s j u.2*s j u.2)*((s j c*s j q.2)*((X[V,W,h]).ell (f,c) u*
          actualOldNativeAllChannelPhysicalDF432 (step:=step) V h u.1 u.2 q)):=by ring
        _=_:=by rw [actualOldNativePhysicalPauliSignSq432,one_mul]
    rw [hh]
    ring
theorem actualOldNativePhysicalPauliRawNoise432(j:Fin 3)(V W W':Config M.val)(h:H)
    (e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hF:δF≤actualOldNativeUniformDeltaF432)
    (hL:rawSiteOK432 G[h] Us[V,h] e.1)
    (hR:rawSiteOK432 G[h] Us[V,h] (advance e.1 e.2))
    (hBond:rawBondOK432 G[h] Us[V,h] a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d):
    R[PG j V,W'] (h,.inr (e,c)) q=s j c*s j q.2*R[V,W] (h,.inr (e,c)) q:=by
  unfold actualOldNativeAllChannelRawL432
  dsimp only
  rw [actualOldNativePhysicalPauliCopiedDQ432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ
    j V h e c q hδ hsmall hF hL hR hBond hmember]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliRawFine432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliRawNoise432
