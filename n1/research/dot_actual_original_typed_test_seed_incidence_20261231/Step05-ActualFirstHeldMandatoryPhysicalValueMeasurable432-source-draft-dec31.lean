import Step05ActualFirstHeldUsedOriginalPrMeasurable432
import Step05ActualFirstHeldMandatoryPhysicalGeometry432
import ActualOldOriginalMandatoryValueMeasurable432

/-! Full first original literal mandatory value Borel on same Used
chart, actual physical raw six energies and Q/H1 and Pr, fixed
copied determinant and weighted affine current. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
open MeasureTheory
variable {N M:ℕ+}{I P KL Seed:Type}[Fintype I][DecidableEq I][Fintype Seed]
  [Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
local notation "R" => AffineSlot F B ActualFirstSignedChannel432
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L J:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=P))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)



local notation "RG" => actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM
  axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)
variable (hUnique:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 RG U y→∀f:P→SU2,
  (U,f)∈rawMinRelation432 RG y→f=rawRootedMin432 RG U y)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
  (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(W:Config M.val)(rad:ℕ)
variable (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)
      (H:=ActualFirstSignedChannel432)(Z:=A.used→ℝ))
variable (hDconst:∀e:FineLink N,∀z z':A.used→ℝ,
  actualFirstHeldDeterminantValue432 N M L D z (.localPair e)=
  actualFirstHeldDeterminantValue432 N M L D z' (.localPair e))
variable (sg:ℂ)(regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
variable (selectedK:Finset KL)(originalSupport:KL→Finset(NativeSite (N*2).val))
variable (χ:ℝ→ℝ)(δ W0:ℝ)(hχ:Measurable χ)
variable (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)
variable (hchart:∀e,Measurable (chart e))(hhaar:∀e,Measurable (haarExtension e))
local notation "Val" => actualFirstHeldMandatoryPhysicalPrValues432 A L J cutN cutOut
  T hL hNM axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad
  D sg regular Sf Sn selectedK originalSupport χ δ W0 chart haarExtension
variable {Y GeoSeed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype GeoSeed]
variable (Geo:ActualOwnerGeometry (Y:=Y)(Seed:=GeoSeed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=ActualFirstSignedChannel432)(Fr:=FineLink N)(De:=FineLink N)
  (Tag:=ActualReferenceTag M)(Pr:=ActualFirstOriginalPhysicalPr432 N F B regular))

include hUnique hDconst hχ hchart hhaar in
theorem actualFirstHeldMandatoryPhysicalValueMeasurable432
    (β:ℂ)(l:XuGap.ActualGeneratedMandatorySplit851.PhysicalMandatory
      (F:=F)(B:=B)(C:=C)(K0:=K)(De:=FineLink N)(Tag:=ActualReferenceTag M)
      (Pr:=ActualFirstOriginalPhysicalPr432 N F B regular) Geo.selected):
    Measurable (actualMandatoryValue Geo Val β l) := by
  have he:=fun h=>actualFirstHeldRawTaggedSixEnergyMeasurable432 A L J cutN cutOut
    T hL hNM axialDecode member decode δF δQ Cn a b hδ hUnique hard soft step v W rad h
  have hd:∀e:FineLink N,Measurable (fun z:A.used→ℝ=>Val.detLog z e):=by
    intro e
    have hEq:(fun z:A.used→ℝ=>Val.detLog z e)=fun _=>Val.detLog 0 e:=by
      funext z
      simp only [actualFirstHeldMandatoryPhysicalPrValues432,actualFirstHeldMandatoryValues432]
      rw [hDconst e z 0]
    rw [hEq]
    exact measurable_const
  exact XuGap.actualOldOriginalMandatoryValueMeasurable432 Geo Val
    (fun h=>(he h).1) (fun h=>(he h).2.1) (fun h=>(he h).2.2.1)
    (fun h=>(he h).2.2.2.1) (fun h=>(he h).2.2.2.2.1) (fun h=>(he h).2.2.2.2.2)
    (fun h p=>actualFirstHeldAffineCurrentMeasurable432 A (h,p))
    (fun _ _=>measurable_const) hd
    (actualFirstHeldRawTaggedLikelihoodMeasurable432 A L J cutN T hL hNM
      axialDecode member decode δF δQ Cn a b hUnique)
    (actualFirstHeldUsedOriginalPrMeasurable432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn a b hδ hUnique hard soft step v W rad
      regular Sf Sn selectedK originalSupport χ δ W0 hχ chart haarExtension hchart hhaar) β l

theorem actualFirstHeldMandatoryPhysicalFrozenMeasurable432(l:FineLink N):
    Measurable (actualFrozenValue Val l):=measurable_const

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldMandatoryPhysicalValueMeasurable432
