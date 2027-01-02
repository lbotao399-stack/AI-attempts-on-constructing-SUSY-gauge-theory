
import ActualOldNativeScheduledPairBorel432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
 XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairedGaugeFrame851
 XuGap.ActualRepairClippedField851 XuGap.ActualRepairCompatiblePair851 MeasureTheory
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Cell Z:Type}[MeasurableSpace Z]

/-- Same original compact firstFit and all failed tests, with the
independent actual Haar site frame variable rather than held fixed. -/
theorem actualOldNativeFramedGeneratedReferenceJointMeasurable432
    (C:CellComplex (n:=n) (Cell:=Cell))(f:Z → Site n → SU2)(hf:Measurable f)
    (U:Z → Config n)(hU:Measurable U)(a:ℝ)(R:ℕ → ℝ)(rank:Cell → ℕ)
    (net:Cell → List (Site n → SU2))(K:ℕ):
    Measurable (fun z=>gaugeFrame (f z)
      (generatedReference C (gaugeFrame (fun x=>(f z x)⁻¹) (U z)) a R rank net K)):=
  actualOldNativeGaugeFrameMeasurable432 _ _ hf
    ((actualOldNativeGeneratedReferenceMeasurable432 C a R rank net K).comp
      (actualOldNativeGaugeFrameMeasurable432 _ _
        (actualOldNativeInverseFrameMeasurable432 f hf) hU))

/-- Joint Borel of the same literal aligned physical repair pair.
For one fixed ξ roster and exact tag/forest, all four physical
group fields and both original independent Haar site frames vary
jointly. The original Vcolumn is NOT replaced by aligned Vf. -/
theorem actualOldNativeHeldAlignedScheduledJointBorel432
    {FineCell CoarseCell:Type}
    (L:ℕ)(V:Z → Config n)(U:Z → Config m)
    (gf:Z → Site n → SU2)(gc:Z → Site m → SU2)
    (hV:Measurable V)(hU:Measurable U)(hf:Measurable gf)(hc:Measurable gc)
    (CF:CellComplex (n:=n) (Cell:=FineCell))(CC:CellComplex (n:=m) (Cell:=CoarseCell))
    (aF aC:ℝ)(RF RC:ℕ → ℝ)(rankF:FineCell → ℕ)(rankC:CoarseCell → ℕ)
    (netF:FineCell → List (Site n → SU2))(netC:CoarseCell → List (Site m → SU2))
    (KF KC:ℕ)(d0:ℝ)(χ:ℝ → ℝ)(hχ:Measurable χ)
    (F:ActualOldNativeAuxiliaryForestPaths432 n):
    let p:=fun z=>actualOldNativeHeldAlignedScheduledCore432 L (V z) (U z) (gf z) (gc z)
      CF CC aF aC RF RC rankF rankC netF netC KF KC d0 χ F
    Measurable (fun z=>(p z).Vstar) ∧ Measurable (fun z=>(p z).Ustar) ∧
      Measurable (fun z=>(p z).Vf) ∧ Measurable (fun z=>(p z).Vcolumn):=by
  intro p
  let Vs:=fun z=>gaugeFrame (gf z) (generatedReference CF
    (gaugeFrame (fun x=>(gf z x)⁻¹) (V z)) aF RF rankF netF KF)
  let Us:=fun z=>gaugeFrame (gc z) (generatedReference CC
    (gaugeFrame (fun x=>(gc z x)⁻¹) (U z)) aC RC rankC netC KC)
  have hVs:Measurable Vs:=actualOldNativeFramedGeneratedReferenceJointMeasurable432 CF gf hf V hV aF RF rankF netF KF
  have hUs:Measurable Us:=actualOldNativeFramedGeneratedReferenceJointMeasurable432 CC gc hc U hU aC RC rankC netC KC
  exact ⟨hVs,hUs,
    actualOldNativeAlignedFineReadMeasurable432 L Us V Vs hUs hV hVs F.root F.route d0 χ hχ,
    actualOldNativeAlignedFineReadMeasurable432 L Us V V hUs hV hV F.root F.route d0 χ hχ⟩

/-- Exact finite discrete instruction roster glue, allowing dependent
cell types to change between ξ draws while the actual group-field
result type remains fixed. No measurable arbitrary selector assumed. -/
theorem actualOldNativeFiniteInstructionJointMeasurable432
    {I X Y:Type}[Finite I][MeasurableSpace I][MeasurableSingletonClass I]
    [MeasurableSpace X][MeasurableSpace Y]
    (f:I → X → Y)(hf:∀i,Measurable (f i)):
    Measurable (fun z:I×X=>f z.1 z.2):=by
  classical
  intro t ht
  have he:(fun z:I×X=>f z.1 z.2)⁻¹' t=
      ⋃i:I,({i}:Set I)×ˢ ((f i)⁻¹' t):=by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨z.1,rfl,hz⟩
    · rintro ⟨i,hi,hz⟩
      simpa [←hi] using hz
  rw [he]
  exact MeasurableSet.iUnion (fun i=>(measurableSet_singleton i).prod (hf i ht))

#print axioms actualOldNativeFramedGeneratedReferenceJointMeasurable432
#print axioms actualOldNativeHeldAlignedScheduledJointBorel432
#print axioms actualOldNativeFiniteInstructionJointMeasurable432
end
end Step17Source.Occupied.Marked
