import ActualOldPhysicalBankJetWeakBounds432
import ActualOldFrameAllOrderInputReadRebound432
import OriginalActualNativeAdjointPathLipschitz851
/-! Exact finite DQ bank reads are contained in the original complete
physical weak endpoint pair/root and middle-line path bank. The rotated
single physical column has Lie operator norm at most one. No period
dependent bound enters these read reductions. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open XuGap.ActualNativeQuaternionChord851
open XuGap.ActualRepairPathCompatibility851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]

theorem actualOldJetStoredReadsEqRouteReads432(x:Site n)(p:List Step):
    actualOldJetStoredReads432 x p=actualRouteReads x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [actualOldJetStoredReads432,actualRouteReads,ih];cases s <;> rfl

theorem actualOldPhysicalBasedClosedPathLen432(lift:I→LiftVector)(σ:FrameOrder)(K:ℕ)
    (hPair:∀i j o,(actualOrderedLiftRoute o (lift j-lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (lift i)).length≤K)
    (i j:I)(o:FrameOrder):
    (actualOldPhysicalBasedClosedPath432 lift σ i j o).length≤3*K:=by
  have hr:∀p:List Step,(reverseGaugeRoute p).length=p.length:=by
    intro p; induction p with
    | nil=>rfl
    | cons s p ih=>simp [reverseGaugeRoute,ih]
  unfold actualOldPhysicalBasedClosedPath432
  simp only [List.length_append,hr]
  have h1:=hRoot i σ
  have h2:=hPair i j o
  have h3:=hRoot j σ
  omega

theorem actualOldPhysicalBasedClosedPathReads432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)
    (hPair:∀i j o,∀f∈actualRouteReads (endSigned r (canonicalRoute (lift i)))
      (actualOrderedLiftRoute o (lift j-lift i)),chord (U f)≤ε)
    (hRoot:∀i o,∀f∈actualRouteReads r (actualOrderedLiftRoute o (lift i)),chord (U f)≤ε)
    (i j:I)(o:FrameOrder)(f:Link n)
    (hf:f∈actualOldJetStoredReads432 r (actualOldPhysicalBasedClosedPath432 lift σ i j o)):
    ‖fundamental (U f)-(1:Mat2)‖≤ε∧‖fundamental ((U f)⁻¹)-(1:Mat2)‖≤ε:=by
  have hch:chord (U f)≤ε:=by
    rw [actualOldJetStoredReadsEqRouteReads432,actualOldPhysicalBasedClosedPath432,
      routeReads_append,routeReads_append,endSigned_append,
      actualOrderedRouteEndpoint r σ (lift i),actualOrderedRelativeEndpoint r o (lift i) (lift j),
      ←actualOrderedRouteEndpoint r σ (lift j),actualOldFrameReverseRouteReadList432] at hf
    simp only [List.mem_append,List.mem_reverse] at hf
    rcases hf with (h|h)|h
    · exact hRoot i σ f h
    · exact hPair i j o f h
    · exact hRoot j σ f h
  constructor
  · rw [norm_sub_rev,fundamentalChordNorm]
    exact hch
  · rw [norm_sub_rev,fundamentalChordNorm,chordInv]
    exact hch

variable {N:ℕ+}[NeZero N.val]{L J:ℕ}
variable (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
theorem actualOldFiniteConnectorRouteLen432(K:ℕ)(hL:L≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (D.lift i)).length≤K)
    (d:ActualFirstVariableOffsetChoice L J)(i:Fin 3):
    (actualOldFiniteConnectorPathRoute432 D d i).length≤K:=by
  fin_cases i
  · exact hRoot _ _
  · simpa [actualOldFiniteConnectorPathRoute432] using hL
  · have hr:∀p:List Step,(reverseGaugeRoute p).length=p.length:=by
      intro p; induction p with
      | nil=>rfl
      | cons s p ih=>simp [reverseGaugeRoute,ih]
    change (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))).length≤K
    rw [hr]
    exact hRoot _ _

theorem actualOldFiniteConnectorRouteReads432(U:Config N.val)(ε:ℝ)
    (hRootL:∀i o,∀f∈actualRouteReads D.rootL (actualOrderedLiftRoute o (D.lift i)),chord (U f)≤ε)
    (hRootR:∀i o,∀f∈actualRouteReads D.rootR (actualOrderedLiftRoute o (D.lift i)),chord (U f)≤ε)
    (hLine:∀d,∀f∈actualRouteReads (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
      (List.replicate L (.inl D.axis)),chord (U f)≤ε)
    (d:ActualFirstVariableOffsetChoice L J)(i:Fin 3)(f:Link N.val)
    (hf:f∈actualOldJetStoredReads432 (actualOldFiniteConnectorPathStart432 D d i)
      (actualOldFiniteConnectorPathRoute432 D d i)):
    ‖fundamental (U f)-(1:Mat2)‖≤ε∧‖fundamental ((U f)⁻¹)-(1:Mat2)‖≤ε:=by
  have hch:chord (U f)≤ε:=by
    rw [actualOldJetStoredReadsEqRouteReads432] at hf
    fin_cases i
    · exact hRootL _ _ _ hf
    · exact hLine _ _ hf
    · change f∈actualRouteReads (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift (D.member d))))
        (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift (D.member d)))) at hf
      rw [actualOldFrameReverseRouteReadList432,List.mem_reverse] at hf
      exact hRootR _ _ _ hf
  constructor
  · rw [norm_sub_rev,fundamentalChordNorm]
    exact hch
  · rw [norm_sub_rev,fundamentalChordNorm,chordInv]
    exact hch
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBasedClosedPathReads432
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorRouteReads432
