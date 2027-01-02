import ActualMeasuredMarkedIncomingSharpJan02
import ActualOldSignedPhysicalFaceChord432

/-! The actual first-inversion bubble roster is not an arbitrary
closed-path collection: each occurrence has two distinct axes and a
literal square with its original prefix and reverse. This source also
records the exact transport concatenation/reversal needed by the selected
master's native chord receipt. Source-only. -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}

theorem actualFirstInversionDistinctJan02 (w:List Step)(p:Inversion)
    (h:firstInversion w=some p):stepAxis p.a≠stepAxis p.b:=by
  induction w generalizing p with
  | nil=>simp [firstInversion] at h
  | cons a w ih=>
    cases w with
    | nil=>simp [firstInversion] at h
    | cons b tail=>
      simp only [firstInversion] at h
      split at h
      · have hp:({prefix:=[],a:=a,b:=b,suffix:=tail}:Inversion)=p:=Option.some.inj h
        subst p
        exact ne_of_gt (by assumption)
      · cases e:firstInversion (b::tail) with
        | none=>simp [e] at h
        | some q=>
          simp only [e,Option.map_some,Option.some.injEq] at h
          subst p
          exact ih q e

theorem actualBubbleLoopsMemberJan02 (fuel:ℕ)(w l:List Step)
    (h:l∈(bubbleLoops fuel w).1):
    ∃p:Inversion,stepAxis p.a≠stepAxis p.b ∧ l=swapLoop p:=by
  induction fuel generalizing w l with
  | zero=>simp [bubbleLoops] at h
  | succ f ih=>
    cases e:firstInversion w with
    | none=>simp [bubbleLoops,e] at h
    | some p=>
      simp only [bubbleLoops,e,List.mem_cons] at h
      rcases h with hl|hl
      · exact ⟨p,actualFirstInversionDistinctJan02 w p e,hl⟩
      · exact ih (swapped p) l hl

theorem actualPaperEndAppendJan02(x:Paper.Lattice N)(p q:List Step):
    actualOccupiedPaperRouteEnd x (p++q)=
      actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [List.cons_append,actualOccupiedPaperRouteEnd,ih]

theorem actualPaperTransportAppendJan02(U:Paper.GaugeField N)(x:Paper.Lattice N)
    (p q:List Step):
    actualOccupiedPaperTransport U x (p++q)=
      actualOccupiedPaperTransport U x p*
      actualOccupiedPaperTransport U (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualOccupiedPaperTransport,actualOccupiedPaperRouteEnd]
  | cons s p ih=>
    simp only [List.cons_append,actualOccupiedPaperTransport,actualOccupiedPaperRouteEnd,ih,mul_assoc]

theorem actualPaperEndStepBackJan02(x:Paper.Lattice N)(s:Step):
    actualOccupiedPaperEnd (actualOccupiedPaperEnd x s) (reversedStep s)=x:=by
  cases s <;> simp [actualOccupiedPaperEnd,reversedStep]

theorem actualPaperTransportStepBackJan02(U:Paper.GaugeField N)(x:Paper.Lattice N)
    (s:Step):
    actualOccupiedPaperTransport U (actualOccupiedPaperEnd x s) [reversedStep s]=
      (actualOccupiedPaperTransport U x [s])⁻¹:=by
  cases s <;> simp [actualOccupiedPaperTransport,actualOccupiedPaperEnd,reversedStep]

theorem actualPaperReversePathJan02(U:Paper.GaugeField N)(x:Paper.Lattice N)
    (p:List Step):
    actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p) (reversePath p)=x ∧
    actualOccupiedPaperTransport U (actualOccupiedPaperRouteEnd x p) (reversePath p)=
      (actualOccupiedPaperTransport U x p)⁻¹:=by
  induction p generalizing x with
  | nil=>simp [reversePath,actualOccupiedPaperRouteEnd,actualOccupiedPaperTransport]
  | cons s p ih=>
    have h:=ih (actualOccupiedPaperEnd x s)
    have hr:reversePath (s::p)=reversePath p++[reversedStep s]:=by
      simp [reversePath]
    rw [hr,actualPaperEndAppendJan02,actualPaperTransportAppendJan02]
    simp only [actualOccupiedPaperRouteEnd] at h ⊢
    rw [h.1,h.2]
    constructor
    · exact actualPaperEndStepBackJan02 x s
    · rw [actualPaperTransportStepBackJan02]
      simp [actualOccupiedPaperTransport,mul_inv_rev]

theorem actualPaperSquareEndJan02(x:Paper.Lattice N)(a b:Step):
    actualOccupiedPaperRouteEnd x [a,b,reversedStep a,reversedStep b]=x:=by
  cases a <;> cases b <;>
    simp [actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd,reversedStep] <;> abel

theorem actualPaperBubbleTransportJan02(U:Paper.GaugeField N)(x:Paper.Lattice N)
    (p:Inversion):
    let y:=actualOccupiedPaperRouteEnd x p.prefix
    let A:=actualOccupiedPaperTransport U x p.prefix
    actualOccupiedPaperTransport U x (swapLoop p)=
      A*actualOccupiedPaperTransport U y [p.a,p.b,reversedStep p.a,reversedStep p.b]*A⁻¹:=by
  dsimp only
  unfold swapLoop
  rw [actualPaperTransportAppendJan02,actualPaperTransportAppendJan02,
    actualPaperEndAppendJan02,actualPaperSquareEndJan02,
    (actualPaperReversePathJan02 U x p.prefix).2]
  group

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
