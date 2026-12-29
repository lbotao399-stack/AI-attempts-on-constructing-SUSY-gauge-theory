import PhysicalSelection.PhysicalCatalogue

/-! Simultaneous central selection on the countable compact words, odd slabs,
supercharge bands, true parity, heat matrices and group operators. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 9600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 2000000
variable {H W I J G Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group G] [TopologicalSpace G]
    [FrechetUrysohnSpace G] [Encodable I] [Encodable J] [Nonempty J] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)} [MeasurableSpace Λ]
    {p : Set Λ → H →L[ℂ] H} (P : ActualCentralPVM (F := F) p)
    (D : PhysicalCatalogue F p I J G) (gen : ∀ j, IsTranslationGenerator S j (F.susy.P j))
    (M : Bool × W → OriginalU06HeatFamily851 S)
    (hM : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f)
    (h0 : S.cut 0 F.vacuum = F.vacuum) (K : ActualOperators8Labels F)
    {O : ℕ → H →L[ℂ] H} (slab : SlabLimits F p O)
    (q bar : Fin 2 → Module.End ℂ W)
    (left : ∀ i p w, SmoothHeatWard (M (p,w)) (M (!p,q i w)) (F.susy.Q i) (F.susy.bar i) p)
    (right : ∀ i p w, SmoothHeatWard (M (p,w)) (M (!p,bar i w)) (F.susy.bar i) (F.susy.Q i) p)
local notation "B" => D.groupSeed gen
local notation "B0" => D.heatList gen M
local notation "d" => actualCompleteSpectralSeed S B0
local notation "w" => D.roster gen M O
local notation "L" => D.positions
local notation "nΓ" => physical_sign_code I
local notation "hΓ" => physical_code F D.T D.g D.A (gen 0)
local notation "hQ" => physical_charge_mem F D.T D.g D.A (gen 0) M D.b

include h0 K slab left right in
theorem PhysicalCatalogue.common_carrier :
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h : ActualRNGramGood p P w x,
      let U := fun i j => actualCommonCentralRNGram p P (w i) (w j) x
      letI := actualGramFiberNorm U h.1 h.2
      letI := actualGramFiberInner U h.1 h.2
      letI := actualGramFiber_complete U h.1 h.2
      let v := actualGramFiberBasis U h.1 h.2
      ⟪v 0,v 0⟫_ℂ = 1 →
      ∃ C : ActualRNClosureSpectrum S d v actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
      ∃ rd : ∀ n, OriginalRNReadEq851 d C.R (S.read (originalRNPhysicalCutFamily851 L n))
        (C.spectrum.read (originalRNPhysicalCutFamily851 L n)),
      let band := originalRNPhysicalReadBand851 L S C.spectrum d C.R
        (originalRNPhysicalCutReadOld851 L S C.spectrum d C.R rd)
      ∃ R : ActualRNU18Registry C.spectrum W G,
        R.F = originalRNPhysicalBasisContinuum851 L B M D.b C rd F hM D.span ∧
        (R.Ω : actualGramFiber U h.1 h.2) = v 0 ∧
        R.A.P = D.T.P ∧ R.A.G = D.T.G ∧ R.a = D.a ∧ R.z = D.z ∧
        R.Q = originalRNPhysicalSelectedChargeFamily851 F gen C band hQ false ∧
        R.B = originalRNPhysicalSelectedChargeFamily851 F gen C band hQ true ∧
        R.T = originalRNPhysicalBasisGrade851 L B M D.b C F nΓ hΓ ∧ RegistryWard R q bar := by
  have hb := physical_seed_center F D.T (gen 0) p P D.dense h0 D.trans K D.bare D.action
  have hg := D.centerSeed P gen h0 K
  have hp := originalRNPhysicalBasisPoincareMetadataAE851 p P M D.b hM D.dense h0 D.trans
    D.simple (D.base O) (physical_seed F (gen 0)) rfl hb D.T D.g D.hg D.A D.center D.action
    D.regular D.pos D.size D.strong D.zero
  have hd := actualOriginalPhysicalCatalogueDense_ae L p P M D.b hM D.span D.dense h0
    D.trans D.simple D.f D.hf O B hg D.approx
  have he := actualRNPhysicalGradeVacuum_ae L p P M D.b D.dense h0 D.trans (D.base O) B rfl nΓ hΓ
  have ho := actualRNTrueSlabOddGrade_ae p P D.dense h0 D.trans D.simple w O slab.center
    actualCombinedOddIndex (actualRNPrimitiveRoster_step (originalRNPhysicalOldCode851 J I nΓ))
    (actualCombinedSourceRoster_odd (F.vacuum:H) (actualOriginalCatalogueWordRoster F D.b D.f D.hf)
      (fun n => O n F.vacuum) d) slab.grade (actualRNPhysicalGradeStep L B M D.b F nΓ hΓ (D.base O))
    slab.scale slab.nonneg slab.c slab.hc slab.limit slab.two slab.four slab.free
  filter_upwards [hp,hd,he,ho] with x xp xd xe xo
  intro h
  let U := fun i j => actualCommonCentralRNGram p P (w i) (w j) x
  letI := actualGramFiberNorm U h.1 h.2
  letI := actualGramFiberInner U h.1 h.2
  letI := actualGramFiber_complete U h.1 h.2
  letI := gram_count U h.1 h.2
  dsimp only
  intro unit
  obtain ⟨C,rd,rank,T,ht,hm,hW,hfix⟩ := xp h
  refine ⟨C,rd,?_⟩
  obtain ⟨R,hF,hΩ,hT,ha,hz,hq,hb',hs,hw⟩ := physical_carrier (K := actualGramFiber U h.1 h.2) (v := actualGramFiberBasis U h.1 h.2) D.T D.g F B M D.b C rd hM D.span
    gen hQ nΓ hΓ (before_grade D.bare D.dense).2 T ht hm D.a D.z D.bare hW hfix
    D.hg D.mom D.labels D.test q bar D.parity left right (xd h C rd) (xo h) (xe h C) unit rank
  exact ⟨R,hF,hΩ,(congrArg (fun T => T.P) hT).trans ht,(congrArg (fun T => T.G) hT).trans hm,ha,hz,hq,hb',hs,hw⟩

#print axioms XuGap.NativeSchwartz.PhysicalCatalogue.common_carrier
end XuGap.NativeSchwartz
