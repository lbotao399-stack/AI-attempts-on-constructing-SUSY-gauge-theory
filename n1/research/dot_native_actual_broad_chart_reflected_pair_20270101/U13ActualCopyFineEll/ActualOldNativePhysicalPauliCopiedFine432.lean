import ActualOldNativePhysicalPauliSignedColumn432
import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldRegisteredSameLevelGaugeCoreUnified432
/-! Exact actual all-H copied fine derivative and literal fine contour
ell under one physical Pauli half-turn. Same copied replica, signed
path and original finite Fourier lift; no independently rotated row. -/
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
open Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
local notation "s" => actualOldNativePhysicalPauliSign432
local notation "H" => ActualOldNativeAffineChannel432
local notation "PG" => actualOldNativePhysicalPauliField432
theorem actualOldNativePhysicalPauliAdjointMatrix432(j c d:Fin 3):
    actualOldNativeAdjointReal432 (actualOldNativePhysicalPauliHalfTurn432 j) c d=
      if c=d then s j c else 0:=by
  exact actualOldNativePhysicalPauliHalfTurnAdj432 j c d
theorem actualOldNativePhysicalPauliSandwich432(j c d:Fin 3)(B:Matrix (Fin 3) (Fin 3) ℝ):
    (actualOldNativeAdjointReal432 (actualOldNativePhysicalPauliHalfTurn432 j)*B*
      (actualOldNativeAdjointReal432 (actualOldNativePhysicalPauliHalfTurn432 j))ᵀ) c d=
      s j c*s j d*B c d:=by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,actualOldNativePhysicalPauliAdjointMatrix432]
  simp [ite_mul,mul_ite,eq_comm,mul_assoc,mul_left_comm,mul_comm]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
theorem actualOldNativePhysicalPauliCopiedDF432(j:Fin 3)(V:Config M.val)(h:H)
    (f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    actualOldNativeAllChannelPhysicalDF432 (step:=step) (N:=N) (PG j V) h f c q=
      s j c*s j q.2*actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q:=by
  unfold actualOldNativeAllChannelPhysicalDF432
  dsimp only
  rw [actualOldNativePhysicalPauliReplica432,actualOldNativePhysicalPauliSignedField432]
  apply actualOldNativePhysicalPauliSignedColumn432
  intro p
  exact (actualOldNativePhysicalPauliCurvatureJet432 j _ f.1 (orderedFaceAxis f.2 0)
    (orderedFaceAxis f.2 1) p.1 p.2 c).trans (by ring)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "X[" V "," W "," h "]" => actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut h
theorem actualOldNativePhysicalPauliCopiedEll432(j:Fin 3)(V W W':Config M.val)(h:H)
    (f u:RegisteredFace N.val)(c d:Fin 3):
    (X[PG j V,W',h]).ell (f,c) (u,d)=s j c*s j d*(X[V,W,h]).ell (f,c) (u,d):=by
  let U:=actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
  let g:=fun _:Site N.val=>actualOldNativePhysicalPauliHalfTurn432 j
  have hc:=actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
    U g cut f.1 u.1 f.2 u.2
  have hh:=congrArg (fun A:Matrix (Fin 3) (Fin 3) ℝ=>A c d) hc
  dsimp [g] at hh
  rw [actualOldNativePhysicalPauliSandwich432] at hh
  simp only [Matrix.of_apply] at hh
  unfold actualOldNativeAllChannelCopiedInput432 registeredOrdinaryInput
  dsimp only
  rw [actualOldNativePhysicalPauliReplica432,actualOldNativePhysicalPauliSignedField432]
  exact hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliSandwich432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliCopiedDF432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliCopiedEll432
