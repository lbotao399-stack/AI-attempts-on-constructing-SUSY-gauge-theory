import ActualIntrinsicOriginalLocalAuxReadJan02
import ActualIntrinsicEmittedBankReplayJan02
import ActualRestoredGroupedPriorFlagZeroJan02
import ActualIntrinsicSeedOwnerQueryJan02

/-! Exact post-graph emitted Bad support repair. The original
local activity's X remains its current gas/overlap support.
Its emitted support Y is X plus the immutable queried Bad
sites. The direct canonical Option succeeds only if the
actual flags on Y equal the literal assigned D, so the
original integrated coefficient is ALREADY zero when that
enlarged predicate fails. The connected log and negative
restoration multiplicities are computed using the OLD X;
only the output label's support is enlarged afterward.
No new activity, no changed Ursell or exponent divisor,
no differentiation of an Option guard. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators

section ActualOptionZero
variable {n m:ℕ}{S A B T I J C Aux G X Label Out Site0:Type*}
 [Fintype A][Nonempty A][Fintype B][Nonempty B][Fintype T]
 [Fintype I][Fintype J][Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
 [Fintype G][Nonempty G][Fintype X][Fintype Out][LinearOrder Out][DecidableEq Site0]
variable (U:S→Config n)(treeW:Site m→T→ℝ)(treeUnit:∀s,∑t:T,treeW s t=1)
variable (x:S)(len:C→ℕ)
local notation "Sample"=>ActualOldReverseWholeRawSample432 m A B T I J
local notation "Ext"=>CoeffExt (Out:=Out)
local notation "Dref"=>actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)
variable (compile:Label→Sample→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→Option Ext)
variable (Y D:Label→Finset Site0)(Bad:Finset Site0)
variable (hPresent:∀l s c a g p w,compile l s c a g p=some w→Bad∩Y l=D l)

/-- If every actual local source decode is absent, the actual
reference coefficient is exactly zero on the unchanged measure.
This is used only to restrict a proof of a nonzero coefficient's
physical support/cover; the fixed potential population is retained. -/
theorem actualIntrinsicOptionNoSuccessZeroJan02(l:Label)(out:Finset Out)
    (hNone:∀s c a g p,compile l s c a g p=none):
    actualIntrinsicOriginalLocalAuxOptionCoeffJan02 U treeW treeUnit x len compile l out=0:=by
  unfold actualIntrinsicOriginalLocalAuxOptionCoeffJan02
  simp only [hNone]
  have hzero:(fun s:Sample=>repairAuxRead len (fun _ _ _ _=>0:AuxObserver (Aux:=Aux)(G:=G)(X:=X) len))=
      (fun _=>0):=by
    funext s
    have h0:=repair_aux_const_mul len (fun _ _ _ _=>1:AuxObserver (Aux:=Aux)(G:=G)(X:=X) len) (0:ℂ)
    simpa using h0
  rw [hzero]
  have h0:=complete_raw_const_mul Dref (fun _ :Sample=>1) (0:ℂ) x
  simpa using h0

theorem actualIntrinsicOptionNonzeroSomeJan02(l:Label)(out:Finset Out)
    (h:actualIntrinsicOriginalLocalAuxOptionCoeffJan02 U treeW treeUnit x len compile l out≠0):
    ∃s c a g p w,compile l s c a g p=some w:=by
  classical
  by_contra hn
  apply h
  apply actualIntrinsicOptionNoSuccessZeroJan02
  intro s c a g p
  cases he:compile l s c a g p with
  | none=>rfl
  | some w=>exact False.elim (hn ⟨s,c,a,g,p,w,he⟩)

/-- On the same original normalized reference, exact local
absence makes the actual coefficient identically zero.
No boundedness, positivity of the interacting factor or
independently normalized rare law is needed for this zero. -/
theorem actualIntrinsicOptionEmittedMaskZeroJan02(l:Label)(out:Finset Out)
    (h:Bad∩Y l≠D l):
    actualIntrinsicOriginalLocalAuxOptionCoeffJan02 U treeW treeUnit x len compile l out=0:=by
  classical
  have hNone:∀s c a g p,compile l s c a g p=none:=by
    intro s c a g p
    cases he:compile l s c a g p with
    | none=>rfl
    | some w=>exact False.elim (h (hPresent l s c a g p w he))
  exact actualIntrinsicOptionNoSuccessZeroJan02 U treeW treeUnit x len compile l out hNone

/-- The original exterior vector reconstruction from the
literal integrated coefficient reads. No new sample is
drawn for a basis coefficient. -/
def actualIntrinsicOptionReferenceVectorJan02(l:Label):Ext:=
  ∑o:Finset Out,actualIntrinsicOriginalLocalAuxOptionCoeffJan02 U treeW treeUnit x len compile l o •
    actualOutputBasis o

theorem actualIntrinsicOptionReferenceVectorMaskZeroJan02(l:Label)
    (h:Bad∩Y l≠D l):
    actualIntrinsicOptionReferenceVectorJan02 U treeW treeUnit x len compile l=0:=by
  unfold actualIntrinsicOptionReferenceVectorJan02
  simp_rw [actualIntrinsicOptionEmittedMaskZeroJan02 U treeW treeUnit x len compile Y D Bad hPresent l _ h]
  simp
end ActualOptionZero

section ActualOldGraphNewEmission
variable {N:ℕ+}{Site Label Mark Out:Type*}
 [DecidableEq Site][Fintype Label][DecidableEq Label]
 [Fintype Mark][LinearOrder Mark][Fintype Out][LinearOrder Out]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Ext"=>CoeffExt (Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=Mark)(Out:=Out)
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=Out)
variable (Γ:Label→Activity)
variable (test:Label→Finset Site)
def actualEmittedLeafSupportJan02(l:Label):Finset Site:=
  (Γ l).X∪test l
local notation "Y"=>actualEmittedLeafSupportJan02 Γ test
variable (Bad:Finset Site)
variable (hZero:∀l,Bad∩Y l≠(Γ l).D→(Γ l).value=0)

/-- Current original graph/tuple/omitted type is unchanged.
Only this EXTRA output-label geometry is the union of actual
numbered leaf test supports. -/
def actualEmittedRegularSupportJan02 {H:ℕ}(a:ActualFullRegularTuple Γ H):Finset Site:=
  Finset.univ.biUnion (fun i:Fin a.1.val=>Y (a.2 i).1)

theorem actualEmittedRegularSupportOldSubsetJan02 {H:ℕ}(a:ActualFullRegularTuple Γ H):
    actualFullRegularRootedSupport Γ a⊆actualEmittedRegularSupportJan02 Γ test a:=by
  unfold actualFullRegularRootedSupport actualRegularTupleSupport actualEmittedRegularSupportJan02
  apply Finset.biUnion_mono
  intro i _
  exact Finset.subset_union_left

theorem actualFullRegularTupleZeroLeafJan02 {H:ℕ}(odd:Mark→Bool)
    (a:ActualFullRegularTuple Γ H)(i:Fin a.1.val)(hz:(Γ (a.2 i).1).value=0):
    actualFullRegularTupleBank Γ odd a=(fun _=>0):=by
  classical
  have hb:(Γ (a.2 i).1).bank=(fun _=>0):=by
    funext I
    simp [ActualIntegratedFullActivity.bank,hz]
  have hm:(fun _=>0)∈List.ofFn (fun i:Fin a.1.val=>(Γ (a.2 i).1).bank):=by
    exact List.mem_ofFn.mpr ⟨i,hb⟩
  unfold actualFullRegularTupleBank
  split
  · rfl
  · simp [actualFullBankOrderedProdZeroJan02 odd _ hm]

/-- The original regular connected tuple (including its
old X-dependent Ursell and n!) already vanishes outside
the enlarged emitted all-good domain. -/
theorem actualEmittedRegularMaskZeroJan02 {H:ℕ}(odd:Mark→Bool)
    (a:ActualFullRegularTuple Γ H)
    (h:Bad∩actualEmittedRegularSupportJan02 Γ test a≠∅):
    actualFullRegularTupleBank Γ odd a=(fun _=>0):=by
  classical
  obtain ⟨x,hx⟩:=Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨hBad,hY⟩:=Finset.mem_inter.mp hx
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hY
  have hD:(Γ (a.2 i).1).D=∅:=(a.2 i).2
  have hFail:Bad∩Y (a.2 i).1≠(Γ (a.2 i).1).D:=by
    intro he
    have h':x∈Bad∩Y (a.2 i).1:=Finset.mem_inter.mpr ⟨hBad,hi⟩
    rw [he,hD] at h'
    exact Finset.notMem_empty _ h'
  exact actualFullRegularTupleZeroLeafJan02 Γ odd a i (hZero _ hFail)

/-- A nonzero omitted correction multiplicity contributes
exactly the same ordered original connected regular leaves,
now retaining their additional outgoing test support. -/
variable (F:Finset Label)
def actualEmittedRestoredSupportJan02 {H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):Finset Site:=
  (actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).biUnion Y∪
    ((Finset.univ.filter fun a=>mult a≠0).biUnion
      (fun a=>actualEmittedRegularSupportJan02 Γ test a.val))

def actualEmittedRestoredAssignedJan02:Finset Site:=
  (actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).biUnion (fun l=>(Γ l).D)

/-- Zero of a genuine positive-multiplicity omitted correction
annihilates the same original restored product. No new
factorial, unordered tuple or added exclusion. -/
theorem actualFullRestoredPackingZeroCorrectionJan02 {H:ℕ}
    (odd:Mark→Bool)(mult:actualFullOmittedRegular Γ F (H:=H)→ℕ)
    (a:actualFullOmittedRegular Γ F (H:=H))(ha:mult a≠0)
    (hz:actualFullRegularTupleBank Γ odd a.val=(fun _=>0)):
    actualFullRestoredPackingBank Γ F odd mult=(fun _=>0):=by
  classical
  let corrections:=List.ofFn fun i:Fin (Fintype.card (actualFullOmittedRegular Γ F (H:=H)))=>
    let b:actualFullOmittedRegular Γ F (H:=H):=(Fintype.equivFin _).symm i
    List.replicate (mult b) (actualFullCorrectionCopy Γ F odd b)
  have hCopy:actualFullCorrectionCopy Γ F odd a=(fun _=>0):=by
    funext I
    simp [actualFullCorrectionCopy,hz]
  have hm:(fun _=>0)∈corrections.flatten:=by
    apply List.mem_flatten.mpr
    refine ⟨List.replicate (mult a) (actualFullCorrectionCopy Γ F odd a),?_,?_⟩
    · apply List.mem_ofFn.mpr
      exact ⟨(Fintype.equivFin _) a,by simp⟩
    · rw [hCopy]
      exact List.mem_replicate.mpr ⟨ha,rfl⟩
  have hProd:=actualFullBankOrderedProdZeroJan02 odd
      (((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.map (fun l=>(Γ l).bank))++
      corrections.flatten) (List.mem_append_right _ hm)
  unfold actualFullRestoredPackingBank
  dsimp only
  change (fun I=>(∏a:actualFullOmittedRegular Γ F (H:=H),((mult a).factorial:ℂ)⁻¹) •
    actualFullBankOrderedProd odd
      (((actualSelectedFlaggedRoster (actualFullActivityShape Γ) F).toList.map (fun l=>(Γ l).bank))++
        corrections.flatten) I)=(fun _=>0)
  rw [hProd]
  simp

/-- The original restored bank already vanishes unless the
enlarged emitted support has EXACTLY its original union
of assigned flags. Current overlap, exclusion, correction
multiplicity and every numerical bank remain unchanged. -/
theorem actualEmittedRestoredMaskZeroJan02 {H:ℕ}
    (odd:Mark→Bool)(mult:actualFullOmittedRegular Γ F (H:=H)→ℕ)
    (h:Bad∩actualEmittedRestoredSupportJan02 Γ test F mult≠
      actualEmittedRestoredAssignedJan02 Γ F):
    actualFullRestoredPackingBank Γ F odd mult=(fun _=>0):=by
  classical
  by_cases hFlag:∃l∈actualSelectedFlaggedRoster (actualFullActivityShape Γ) F,
      Bad∩Y l≠(Γ l).D
  · obtain ⟨l,hl,he⟩:=hFlag
    exact actualFullRestoredPackingZeroLeafJan02 Γ F odd mult l hl (hZero l he)
  by_cases hReg:∃a:actualFullOmittedRegular Γ F (H:=H),mult a≠0∧
      Bad∩actualEmittedRegularSupportJan02 Γ test a.val≠∅
  · obtain ⟨a,ha,hBad⟩:=hReg
    exact actualFullRestoredPackingZeroCorrectionJan02 Γ F odd mult a ha
      (actualEmittedRegularMaskZeroJan02 Γ test Bad hZero odd a.val hBad)
  exfalso
  apply h
  push_neg at hFlag hReg
  ext x
  simp only [actualEmittedRestoredSupportJan02,actualEmittedRestoredAssignedJan02,
    Finset.mem_inter,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hb,⟨l,hl,hx⟩|⟨a,hm,hx⟩⟩
    · exact ⟨l,hl,(hFlag l hl ▸ Finset.mem_inter.mpr ⟨hb,hx⟩)⟩
    · have he:=hReg a hm
      have h':x∈Bad∩actualEmittedRegularSupportJan02 Γ test a.val:=
        Finset.mem_inter.mpr ⟨hb,hx⟩
      rw [he] at h'
      exact False.elim (Finset.notMem_empty _ h')
  · rintro ⟨l,hl,hx⟩
    have hh:=Finset.mem_inter.mp ((hFlag l hl).symm ▸ hx)
    exact ⟨hh.1,Or.inl ⟨l,hl,hh.2⟩⟩
end ActualOldGraphNewEmission

section Regroup
variable {Q Key M:Type*}[DecidableEq Q][DecidableEq Key][AddCommMonoid M]
/-- Geometry refinement after the original numerical banks.
Sum signed q exactly once, using the new physical emission
key with its actual enlarged support. No old compatibility
graph is recomputed and no q is dropped. -/
theorem actualPostGraphEmissionRegroupJan02(qs:Finset Q)(key:Q→Key)(value:Q→M):
    (∑k∈qs.image key,∑q∈qs.filter (fun q=>key q=k),value q)=∑q∈qs,value q:=
  Finset.sum_fiberwise_of_maps_to (fun q hq=>Finset.mem_image_of_mem key hq) value
end Regroup
end
end Step17Source.Occupied.Marked
