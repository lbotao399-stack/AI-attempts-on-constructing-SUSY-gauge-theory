import ActualMeasuredMarkedEntrySharpJan02

/-! Exact incoming centered reindex of the sharper numbered Gin envelope.
No new graph, path or cut, and no changed field. The only new hypothesis is
the literal bubble bound for the selected field and its original signed
pulls. Source-only. -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}

def actualSharpBubbleBoundJan02 (U:Paper.GaugeField N)(k:ℕ)(δ:ℝ):Prop :=
  ∀(i:SpinSite N)(p:ExplicitMarkKey k i.1)(q:Fin k)(e:Fin 3),
    actualMeasuredMarkedPriceJan02 δ p q=δ →
    |actualStationaryPaperCurvature
      (actualOccupiedPaperTransport U i.1 (actualMarkedLoop p q)) e|≤δ

def actualExplicitPhysicalGraphSharpEntryEnvelopeJan02
    (k:ℕ)(B:PhysicalRawDegreeRow N k)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a δ:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let A:=fun (t:Paper.Lattice N)(h:ActualStationaryHChannel)=>
    (actualStationaryGraphChannelPush h t
      (actualExplicitMeasuredSharpDegreeEnvelopeJan02 k B
        (actualStationaryHPullField h t U)
        (r∘actualStationaryHPositiveRead h t) referenceCut
        (actualOldSignedPhysicalPulledCut432 h t currentCut) stride a δ)).labelledEntryAbsJan02
  {Path i j:=Σ t:Paper.Lattice N,Σ h:ActualStationaryHChannel,(A t h).Path i j
   coeff i j p:=(1/((Fintype.card (Paper.Lattice N):ℂ)*
      (Fintype.card ActualStationaryHChannel:ℂ))) • (A p.1 p.2.1).coeff i j p.2.2
   lift i j p:=(A p.1 p.2.1).lift i j p.2.2
   reads i j p:=(A p.1 p.2.1).reads i j p.2.2
   weight i j p:=(A p.1 p.2.1).weight i j p.2.2
   weight_nonneg i j p:=(A p.1 p.2.1).weight_nonneg i j p.2.2}

def explicitGraphSharpEntryEnvelopeJan02 (G:ExplicitGraphState N)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a δ:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  match G with
  | none=>ActualCountableColorPath.zero
  | some g=>
    (actualExplicitPhysicalGraphSharpEntryEnvelopeJan02 1 (actualRawGraphColorProjectFirstJan02 g.first) U r g.cut cut stride a δ).add
      (actualExplicitPhysicalGraphSharpEntryEnvelopeJan02 2 (actualRawGraphColorProjectSecondJan02 g.second) U r g.cut cut stride a δ)

def explicitIncomingGraphSharpEntryEnvelopeJan02 (G:ExplicitGraphState N)
    (s:ActualSmoothOccupiedStep)(X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(a δ:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldU:Paper.GaugeField N:=fun e=>X (e.1+c,e.2)
  let oldRead:ActualStationaryLink N→List Read:=fun e=>r (e.1+c,e.2)
  let old:=explicitGraphSharpEntryEnvelopeJan02 G oldU (cut-c) oldRead 1 a δ
  actualOldHistoryStationaryReindex432 old (fun i=>(i.1-c,i.2))



variable (k:ℕ)(B:PhysicalRawDegreeRow N k)(U:Paper.GaugeField N)
variable (r:ActualStationaryLink N→List Read)
variable (referenceCut currentCut:Paper.Lattice N)(stride:ℕ)(a δ:ℝ)

def actualExplicitPhysicalGraphSharpEnvelopeIsoJan02 :
    ActualOldColorPathLiftIso432
      (actualExplicitPhysicalGraphAverage k U r referenceCut currentCut stride a B)
      (actualExplicitPhysicalGraphSharpEntryEnvelopeJan02 k B U r referenceCut currentCut stride a δ) :=
  let u:=fun (t:Paper.Lattice N)(g:ActualStationaryHChannel)=>
    actualExplicitGraphChannelEnvelopeIsoJan02
      (actualExplicitMeasuredSharpDegreeIsoJan02 k B
        (actualStationaryHPullField g t U)
        (r∘actualStationaryHPositiveRead g t) referenceCut
        (actualOldSignedPhysicalPulledCut432 g t currentCut) stride a δ) g t
  ⟨fun i j=>Equiv.sigmaCongrRight (fun t=>Equiv.sigmaCongrRight (fun g=>(u t g).shape i j)),
    fun i j p=>(u p.1 p.2.1).lift i j p.2.2⟩

theorem actualExplicitPhysicalGraphSharpEnvelopeDomJan02 (hδ:0≤δ)
    (h:∀t g,actualSharpBubbleBoundJan02 (actualStationaryHPullField g t U) k δ):
    ActualEntryDominatesJan02
      (actualExplicitPhysicalGraphSharpEnvelopeIsoJan02 k B U r referenceCut currentCut stride a δ):=by
  intro i j p c d
  rcases p with ⟨t,g,p⟩
  simp only [actualExplicitPhysicalGraphAverage,actualExplicitPhysicalGraphSharpEntryEnvelopeJan02,
    actualExplicitPhysicalGraphSharpEnvelopeIsoJan02,Equiv.sigmaCongrRight_apply,Matrix.smul_apply,
    smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (actualExplicitGraphChannelEnvelopeDomJan02 _
      (actualExplicitMeasuredSharpDegreeDomJan02 k B (actualStationaryHPullField g t U)
        (r∘actualStationaryHPositiveRead g t) referenceCut
        (actualOldSignedPhysicalPulledCut432 g t currentCut) stride a δ hδ (h t g)) g t i j p c d)
    (norm_nonneg _)

def actualExplicitGraphSharpEnvelopeIsoJan02 (G:ExplicitGraphState N)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(stride:ℕ)(a δ:ℝ):
    ActualOldColorPathLiftIso432 (explicitGraphBank G U cut r stride a)
      (explicitGraphSharpEntryEnvelopeJan02 G U cut r stride a δ) :=by
  cases G with
  | none=>exact ActualOldColorPathLiftIso432.refl _
  | some g=>exact (actualExplicitPhysicalGraphSharpEnvelopeIsoJan02 1
      (actualRawGraphColorProjectFirstJan02 g.first) U r g.cut cut stride a δ).add
      (actualExplicitPhysicalGraphSharpEnvelopeIsoJan02 2
        (actualRawGraphColorProjectSecondJan02 g.second) U r g.cut cut stride a δ)

theorem actualExplicitGraphSharpEnvelopeDomJan02 (G:ExplicitGraphState N)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(stride:ℕ)(a δ:ℝ)(hδ:0≤δ)
    (h:∀t g,actualSharpBubbleBoundJan02 (actualStationaryHPullField g t U) 1 δ ∧
      actualSharpBubbleBoundJan02 (actualStationaryHPullField g t U) 2 δ): 
    ActualEntryDominatesJan02 (actualExplicitGraphSharpEnvelopeIsoJan02 G U r cut stride a δ):=by
  cases G with
  | none=>intro i j p;exact Empty.elim p
  | some g=>exact actualEntryDomAddJan02 _ _
      (actualExplicitPhysicalGraphSharpEnvelopeDomJan02 1
        (actualRawGraphColorProjectFirstJan02 g.first) U r g.cut cut stride a δ hδ
          (fun t h0=>(h t h0).1))
      (actualExplicitPhysicalGraphSharpEnvelopeDomJan02 2
        (actualRawGraphColorProjectSecondJan02 g.second) U r g.cut cut stride a δ hδ
          (fun t h0=>(h t h0).2))

def actualExplicitIncomingSharpEnvelopeIsoJan02 (G:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(a δ:ℝ):
    ActualOldColorPathLiftIso432 (explicitIncomingBank G s U cut r a)
      (explicitIncomingGraphSharpEntryEnvelopeJan02 G s U cut r a δ) :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let u:=actualExplicitGraphSharpEnvelopeIsoJan02 G (fun e=>U (e.1+c,e.2))
    (fun e=>r (e.1+c,e.2)) (cut-c) 1 a δ
  ⟨fun i j=>u.shape (i.1-c,i.2) (j.1-c,j.2),fun i j p=>u.lift _ _ p⟩

theorem actualExplicitIncomingSharpEnvelopeDomJan02 (G:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
    (cut:Paper.Lattice N)(a δ:ℝ)(hδ:0≤δ)
    (h:let sh:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
       ∀t g,actualSharpBubbleBoundJan02
         (actualStationaryHPullField g t (fun e=>U (e.1+sh,e.2))) 1 δ ∧
         actualSharpBubbleBoundJan02
         (actualStationaryHPullField g t (fun e=>U (e.1+sh,e.2))) 2 δ):
    ActualEntryDominatesJan02 (actualExplicitIncomingSharpEnvelopeIsoJan02 G s U r cut a δ):=by
  intro i j p c d
  let sh:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  exact actualExplicitGraphSharpEnvelopeDomJan02 G (fun e=>U (e.1+sh,e.2))
    (fun e=>r (e.1+sh,e.2)) (cut-sh) 1 a δ hδ h
    (i.1-sh,i.2) (j.1-sh,j.2) p c d

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
