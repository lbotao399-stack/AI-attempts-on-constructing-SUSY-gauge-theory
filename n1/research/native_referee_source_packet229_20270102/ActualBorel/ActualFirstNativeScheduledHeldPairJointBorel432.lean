import ActualFirstNativeScheduledHeldPair432
import ActualFirstNativeGraphAlignedFineBorel432
import ActualFirstRawMIDFromNativeMeasurable432
/-! Original first 2N scheduled fine repair precedes true MID map.
Both independent Haar frames vary jointly on the same draw, the raw
outer undo frame is shared by P0 and the column and the literal
repaired MID is the P0 inner field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
 XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairedGaugeFrame851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
open MeasureTheory
noncomputable section
set_option quotPrecheck false
variable {Z:Type}[MeasurableSpace Z]
variable (N M:ℕ+) (cutF:Paper.Lattice (N*2)) (cutN:Paper.Lattice N)
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable {FineCell CoarseCell:Type}
variable (CF:CellComplex (n := (N*2).val) (Cell := FineCell))
variable (CC:CellComplex (n := M.val) (Cell := CoarseCell))
variable (aF aC:ℝ) (RF RC:ℕ → ℝ) (rankF:FineCell → ℕ) (rankC:CoarseCell → ℕ)
variable (netF:FineCell → List (Site (N*2).val → SU2)) (netC:CoarseCell → List (Site M.val → SU2))
variable (KF KC:ℕ)
theorem actualFirstNativeGraphScheduledReferenceJointBorel432
    {n:ℕ}[NeZero n]{Cell:Type}
    (C:CellComplex (n := n) (Cell := Cell)) (U:Z → Config n) (g:Z → Site n → SU2)
    (hU:Measurable U) (hg:Measurable g) (a:ℝ) (R:ℕ → ℝ) (rank:Cell → ℕ)
    (net:Cell → List (Site n → SU2)) (K:ℕ):
    Measurable (fun z=>actualOldNativeGraphScheduledReference432 (U z) (g z) C a R rank net K) := 
  actualFirstNativeGaugeFrameMeasurable432 _ _ hg
    ((actualFirstNativeGeneratedReferenceMeasurable432 C a R rank net K).comp
      (actualFirstNativeGaugeFrameMeasurable432 _ _
        (actualFirstNativeInverseFrameMeasurable432 g hg) hU))

theorem actualFirstNativeScheduledHeldPairJointBorel432 (L:ℕ)
    (U:Z → Config (N*2).val) (W:Z → Config M.val)
    (gf:Z → Site (N*2).val → SU2) (gc:Z → Site M.val → SU2)
    (hU:Measurable U) (hW:Measurable W) (hf:Measurable gf) (hc:Measurable gc)
    (F:ActualAuxiliaryForestPaths N.val) (d0:ℝ) (χ:ℝ → ℝ) (hχ:Measurable χ):
    let p := fun z=>actualFirstNativeScheduledHeldPair432 N M cutF cutN CF CC (gf z) (gc z)
      aF aC RF RC rankF rankC netF netC KF KC L (U z) (W z) F d0 χ
    Measurable (fun z=>(p z).Vstar)∧Measurable (fun z=>(p z).Ustar)∧
      Measurable (fun z=>(p z).Vf)∧Measurable (fun z=>(p z).Vcolumn) := by
  intro p
  let Vr := fun z=>actualFirstNativeMID432 N cutF cutN (U z)
  let Vs := fun z=>actualFirstNativeScheduledReferenceMID432 N cutF cutN CF (gf z) aF RF rankF netF KF (U z)
  let Us := fun z=>actualFirstNativeScheduledReferenceCoarse432 M CC (gc z) aC RC rankC netC KC (W z)
  have hVr:Measurable Vr := actualFirstNativeMIDMeasurable432 N cutF cutN U hU
  have hVs:Measurable Vs := actualFirstNativeMIDMeasurable432 N cutF cutN _
    (actualFirstNativeGraphScheduledReferenceJointBorel432 CF U
      (fun z x=>(gf z x)⁻¹) hU (actualFirstNativeInverseFrameMeasurable432 gf hf) aF RF rankF netF KF)
  have hUs:Measurable Us := actualFirstNativeGraphScheduledReferenceJointBorel432 CC W
    (fun z x=>(gc z x)⁻¹) hW (actualFirstNativeInverseFrameMeasurable432 gc hc) aC RC rankC netC KC
  exact ⟨hVs,hUs,actualFirstNativeAlignedFineReadMeasurable432 L Us Vr Vs hUs hVr hVs F.root F.route d0 χ hχ,
    actualFirstNativeAlignedFineReadMeasurable432 L Us Vr Vr hUs hVr hVr F.root F.route d0 χ hχ⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGraphScheduledReferenceJointBorel432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeScheduledHeldPairJointBorel432
