import ActualExplicitStationaryMeasuredChronologyJan02
import ActualStationaryGraphHeldReadAgreement432
import ActualOldHistoryPhysicalStationaryRead432

/-! Exact physical held-read source for the explicit finite graph and
scalar completion candidate. No numerical refitting on a selected
raw/mask chart. Source only pending strict native replay. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitStationaryPhysicalReadJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open ActualCountablePathReadAgreement432
open scoped BigOperators Matrix
variable {N : ℕ+} {Read : Type} {agree : Read→Prop}
variable (U V : Paper.GaugeField N) (r : ActualStationaryLink N→List Read)
variable (hr : ∀ e,(∀ b∈r e,agree b)→U e=V e)

def explicitDegreeRead (k : ℕ) (B : PhysicalRawDegreeRow N k)
    (cut0 cut : Paper.Lattice N) (stride : ℕ) (a : ℝ) :
    ActualCountablePathReadAgreement432
      (actualExplicitCanonicalDegreeBank k B U r cut0 cut stride a)
      (actualExplicitCanonicalDegreeBank k B V r cut0 cut stride a) agree where
  shape _ _ := Equiv.refl _
  sameLift _ _ _ := rfl
  sameReads _ _ _ := rfl
  sameWeight _ _ _ := rfl
  coefficient i j p hp := by
    let ep:=actualCandidateShortestRoute i.1 j.1
    have hE:actualOccupiedPaperTransport U i.1 ep=actualOccupiedPaperTransport V i.1 ep:=by
      apply actualOccupiedPaperTransportReads432
      intro e he
      apply hr
      intro b hb
      apply hp
      apply List.mem_flatMap.mpr
      exact ⟨e,List.mem_append.mpr (Or.inl he),hb⟩
    have hC:∀q : Fin k,actualOccupiedPaperTransport U i.1 (actualMarkedLoop p q)=
        actualOccupiedPaperTransport V i.1 (actualMarkedLoop p q):=by
      intro q
      apply actualOccupiedPaperTransportReads432
      intro e he
      apply hr
      intro b hb
      apply hp
      apply List.mem_flatMap.mpr
      exact ⟨e,List.mem_append.mpr (Or.inr (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨q,rfl⟩,he⟩)),hb⟩
    simp only [actualExplicitCanonicalDegreeBank,Equiv.refl_apply]
    rw [hE]
    congr 2
    apply Finset.sum_congr rfl
    intro cs _
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    rw [hC q]

def explicitDegreeAverageRead (k : ℕ) (B : PhysicalRawDegreeRow N k)
    (cut0 cut : Paper.Lattice N) (stride : ℕ) (a : ℝ) :
    ActualCountablePathReadAgreement432
      (actualExplicitPhysicalGraphAverage k U r cut0 cut stride a B)
      (actualExplicitPhysicalGraphAverage k V r cut0 cut stride a B) agree :=
  let H:=fun (t:Paper.Lattice N)(g:ActualStationaryHChannel)=>
    (explicitDegreeRead (actualStationaryHPullField g t U)
      (actualStationaryHPullField g t V) (r ∘ actualStationaryHPositiveRead g t)
      (actualStationaryHPullReadEq432 g t U V r hr) k B cut0
      (actualOldSignedPhysicalPulledCut432 g t cut) stride a).channelPush g t
  {shape:=fun i j=>Equiv.sigmaCongrRight (fun t=>Equiv.sigmaCongrRight (fun g=>(H t g).shape i j))
   sameLift:=fun i j p=>(H p.1 p.2.1).sameLift i j p.2.2
   sameReads:=fun i j p=>(H p.1 p.2.1).sameReads i j p.2.2
   sameWeight:=fun i j p=>(H p.1 p.2.1).sameWeight i j p.2.2
   coefficient:=fun i j p hp=>congrArg (_ • ·) ((H p.1 p.2.1).coefficient i j p.2.2 hp)}

def explicitGraphBankRead (G : ExplicitGraphState N)
    (cut : Paper.Lattice N) (stride : ℕ) (a : ℝ) :
    ActualCountablePathReadAgreement432
      (explicitGraphBank G U cut r stride a)
      (explicitGraphBank G V cut r stride a) agree := by
  cases G with
  | none =>
      exact ⟨fun _ _=>Equiv.refl _,fun _ _ p=>Empty.elim p,
        fun _ _ p=>Empty.elim p,fun _ _ p=>Empty.elim p,fun _ _ p=>Empty.elim p⟩
  | some g =>
      exact (explicitDegreeAverageRead U V r hr 1 (actualRawGraphColorProjectFirstJan02 g.first) g.cut cut stride a).add
        (explicitDegreeAverageRead U V r hr 2 (actualRawGraphColorProjectSecondJan02 g.second) g.cut cut stride a)

def explicitIncomingBankRead (G : ExplicitGraphState N) (s : ActualSmoothOccupiedStep)
    (cut : Paper.Lattice N) (a : ℝ) :
    ActualCountablePathReadAgreement432
      (explicitIncomingBank G s U cut r a) (explicitIncomingBank G s V cut r a) agree :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let U0:Paper.GaugeField N:=fun e=>U (e.1+c,e.2)
  let V0:Paper.GaugeField N:=fun e=>V (e.1+c,e.2)
  let r0:ActualStationaryLink N→List Read:=fun e=>r (e.1+c,e.2)
  actualOldHistoryStationaryReindexRead432
    (explicitGraphBankRead U0 V0 r0 (fun e he=>hr (e.1+c,e.2) he) G (cut-c) 1 a)
    (fun i=>(i.1-c,i.2))

/-- Exact structural incoming lift of the SAME projected prior
bank. Color projection changes coefficient tensors but never
the numbered spatial path labels. -/
theorem explicitIncomingBankReadLiftIsoJan02 (G:ExplicitGraphState N)
    (s:ActualSmoothOccupiedStep)(cut:Paper.Lattice N)(a:ℝ):
    (explicitIncomingBankRead U V r hr G s cut a).liftIso=
      explicitIncomingLiftIso G s U V cut r r a:=by
  cases G with
  | none=>
      simp [explicitIncomingBankRead,explicitGraphBankRead,explicitIncomingLiftIso,
        actualOldHistoryStationaryReindexRead432,ActualCountablePathReadAgreement432.liftIso]
  | some g=>
      unfold explicitIncomingBankRead explicitGraphBankRead explicitIncomingLiftIso
        actualOldHistoryStationaryReindexRead432 ActualCountablePathReadAgreement432.liftIso
      congr 1
      funext i j
      ext p
      rcases p with p|p <;>
        rcases p with ⟨t,g',q⟩ <;>
        simp [explicitDegreeAverageRead,explicitDegreeRead,
          ActualCountablePathReadAgreement432.add,
          ActualCountablePathReadAgreement432.channelPush]

/-- The explicit scalar pair reads the complete actual physical based
loop words for both ordered occurrences. Its unmarked color row is
frozen and identical in both charts. -/
theorem explicitScalarPairRead (B : ActualStationaryScalarTensor N)
    (u : Paper.Lattice N) (p : ScalarOccurrenceKey u)
    (hp : ∀ b∈scalarPairReads r u p,agree b) :
    scalarPairValue B U u p=scalarPairValue B V u p := by
  unfold scalarPairValue
  apply Finset.sum_congr rfl
  intro cs _
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  have he:actualOccupiedPaperTransport U u (scalarOccurrence p q).route=
      actualOccupiedPaperTransport V u (scalarOccurrence p q).route:=by
    apply actualOccupiedPaperTransportReads432
    intro e he
    apply hr
    intro b hb
    apply hp
    apply List.mem_flatMap.mpr
    exact ⟨e,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨q,rfl⟩,he⟩,hb⟩
  rw [he]

theorem explicitAveragedScalarPairRead (B : ActualStationaryScalarTensor N)
    (u : Paper.Lattice N) (p : AveragedScalarKey u)
    (hp : ∀ b∈averagedScalarPairReads r u p,agree b) :
    averagedScalarPairValue B U u p=averagedScalarPairValue B V u p := by
  unfold averagedScalarPairValue
  congr 1
  exact explicitScalarPairRead
    (actualStationaryHPullField p.2.1 p.1 U) (actualStationaryHPullField p.2.1 p.1 V)
    (r ∘ actualStationaryHPositiveRead p.2.1 p.1)
    (actualStationaryHPullReadEq432 p.2.1 p.1 U V r hr) B
    _ p.2.2 hp

end Step17Source.Occupied.ExplicitStationaryPhysicalReadJan02
end
