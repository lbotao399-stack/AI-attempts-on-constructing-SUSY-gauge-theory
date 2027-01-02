import ActualExplicitGlobalSlotIncidenceJan02
import OriginalActualExteriorCoefficientRead851
import OriginalActualSignedWickAssignmentRead851
import ActualPathAssignmentPostWickMass432
import Mathlib.Tactic

/-!
Source-only actual output-fiber allocation for the original selected
physical component graph. Every chosen open carries its original coarse
SITE token. Distinct actual graph components therefore have disjoint
complete projected output support. A fixed global canonical output basis
has at most one supported allocation to component fibers; a key outside
all complete supports cannot occur in a nonzero selected exterior word
coefficient. No extra output partition multiplicity is introduced.
The actual current native dependency closure is not copied into this
lane's strict build. This file does not yet have a Lean replay receipt.
-/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
  XuGap.ActualCanonicalOpenWord851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualWickRecordDecoration851
  XuGap.ActualSignedWickAssignmentRead851 XuGap.ActualOrderedPathProduct851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section

variable {N M : ℕ+} {Owner Γ : Type} [DecidableEq Owner] [Fintype Owner]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "Read" => OldPhysicalRead (N:=N) (M:=M)
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)

variable {n : ℕ} (key : Fin n ↪ K0)
variable (OP : PathMatrix K0 Out) (CP : PathMatrix K0 K0)
variable (own : K0 → Option Owner) (d : ActualPhysicalAssignment key OP CP)
variable (B : Owner → ActualOrdinaryDecoratedRead N.val M.val)
variable (baseRead : Owner → List Read)
variable (raw : Owner → List Read → Finset (Link N.val))
variable (coarse : Owner → List Read → Finset (Link M.val))
variable (L : ℕ)
local notation "rs" r => baseRead r++actualExplicitInputOwnerSiteReadsJan02 key OP CP own d r
local notation "D" r =>
  actualOldOrdinaryDecorateOwnerRead432 (B r) (rs r) (raw r (rs r)) (coarse r (rs r))

/-- The literal actual selected open target site enters the full
projected ordinary support, even if its path has no gauge link. -/
theorem actualExplicitSelectedOpen_supportJan02 (i : Fin n) (r : Owner)
    (hi : own (key i)=some r) (p : OpenOccurrence key OP i) (ho : d i=.inl p) :
    toNativeSite (actualOldComparisonUnderlyingCoord432 p.1).1 ∈
      ordinaryOutputCompleteSupport L (D r) := by
  apply actualOldOrdinaryDecorateOwnerCoarseSite432
  exact List.mem_append_right _
    (actualExplicitOpenOwnerOutputMemJan02 key OP CP own d i r hi p ho)

/-- If two selected opens emit the same physical coarse site, their
literal original owners are joined by the true global projected graph,
regardless of the two signed spin/color target keys or path values. -/
theorem actualExplicitSelectedCommonOpenSite_joinJan02 (i j : Fin n) (r s : Owner)
    (hi : own (key i)=some r) (hj : own (key j)=some s)
    (p : OpenOccurrence key OP i) (q : OpenOccurrence key OP j)
    (hpi : d i=.inl p) (hqj : d j=.inl q)
    (he : (actualOldComparisonUnderlyingCoord432 p.1).1 =
      (actualOldComparisonUnderlyingCoord432 q.1).1) :
    (actualOrdinaryProjectedComponents (fun v => D v) L).Reachable r s := by
  apply actualOrdinarySharedOutputRead_join _ L r s
    (toNativeSite (actualOldComparisonUnderlyingCoord432 p.1).1)
  · exact actualExplicitSelectedOpen_supportJan02 key OP CP own d B baseRead raw coarse L
      i r hi p hpi
  · rw [he]
    exact actualExplicitSelectedOpen_supportJan02 key OP CP own d B baseRead raw coarse L
      j s hj q hqj

/-- The selected actual adapter graph is exactly the original
projected ordinary graph; the coarse-site incidence is not proved on
a separate guessed partition. -/
theorem actualExplicitSelectedCommonOpenSite_projectedJoinJan02
    (cutN : Paper.Lattice N) (i j : Fin n) (r s : Owner)
    (hi : own (key i)=some r) (hj : own (key j)=some s)
    (p : OpenOccurrence key OP i) (q : OpenOccurrence key OP j)
    (hpi : d i=.inl p) (hqj : d j=.inl q)
    (he : (actualOldComparisonUnderlyingCoord432 p.1).1 =
      (actualOldComparisonUnderlyingCoord432 q.1).1) :
    (actualProjectedDecoratedComponents N M L cutN
      (fun r=>actualOldOrdinaryProjectedGraphAdapter432 cutN (D r))).Reachable r s := by
  have hh := actualOldOrdinaryProjectedGraphAdapter_graph432 (N:=N)(M:=M) L cutN (fun r => D r)
  rw [hh]
  exact actualExplicitSelectedCommonOpenSite_joinJan02 key OP CP own d
    B baseRead raw coarse L i j r s hi hj p q hpi hqj he

variable (component : Owner → Γ)

/-- Complete projected support of one actual component. It retains
base paths, removed comparison slots, frozen/negative/priority
and all repair/guard reads, not merely surviving output keys. -/
def actualExplicitComponentOutputSupportJan02 (c : Γ) :
    Finset (NativeSite M.val) := by
  classical
  exact (Finset.univ.filter (fun r => component r=c)).biUnion
    (fun r => ordinaryOutputCompleteSupport L (D r))

theorem actualExplicitComponentOutputSupport_disjointJan02
    (hc : ∀ r s, component r=component s ↔
      (actualOrdinaryProjectedComponents (fun v => D v) L).Reachable r s)
    {c e : Γ} (hne : c≠e) :
    Disjoint
      (actualExplicitComponentOutputSupportJan02 key OP CP own d B baseRead raw coarse L component c)
      (actualExplicitComponentOutputSupportJan02 key OP CP own d B baseRead raw coarse L component e) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  unfold actualExplicitComponentOutputSupportJan02 at hx hy
  obtain ⟨r,hr,hxr⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨s,hs,hxs⟩ := Finset.mem_biUnion.mp hy
  have hr' : component r=c := (Finset.mem_filter.mp hr).2
  have hs' : component s=e := (Finset.mem_filter.mp hs).2
  exact hne (hr'.symm.trans (((hc r s).mpr
    (actualOrdinarySharedOutputRead_join (fun v => D v) L r s x hxr hxs)).trans hs'))

theorem actualExplicitSelectedOpen_component_supportJan02
    (i : Fin n) (r : Owner) (hi : own (key i)=some r)
    (p : OpenOccurrence key OP i) (ho : d i=.inl p) :
    toNativeSite (actualOldComparisonUnderlyingCoord432 p.1).1 ∈
      actualExplicitComponentOutputSupportJan02 key OP CP own d B baseRead raw coarse L
        component (component r) := by
  classical
  unfold actualExplicitComponentOutputSupportJan02
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,?_⟩
  exact actualExplicitSelectedOpen_supportJan02 key OP CP own d B baseRead raw coarse L
    i r hi p ho

local notation "Q" c =>
  actualExplicitComponentOutputSupportJan02 key OP CP own d B baseRead raw coarse L component c

/-- Canonical output basis restriction, by actual coarse SITE—not by
a selected coefficient or by a choice of owner for each color. -/
def actualExplicitOutputBasisFiberJan02 (A : Finset Out) (c : Γ) : Finset Out := by
  classical
  exact A.filter (fun z => toNativeSite (actualOldComparisonUnderlyingCoord432 z).1 ∈ Q c)

theorem actualExplicitOutputBasisFiber_memJan02 (A : Finset Out) (c : Γ) (z : Out) :
    z ∈ actualExplicitOutputBasisFiberJan02 key OP CP own d B baseRead raw coarse L component A c
      ↔ z∈A ∧ toNativeSite (actualOldComparisonUnderlyingCoord432 z).1 ∈ Q c := by
  classical
  exact Finset.mem_filter

theorem actualExplicitOutputBasisFiber_disjointJan02
    (hc : ∀ r s, component r=component s ↔
      (actualOrdinaryProjectedComponents (fun v => D v) L).Reachable r s)
    (A : Finset Out) {c e : Γ} (hne : c≠e) :
    Disjoint
      (actualExplicitOutputBasisFiberJan02 key OP CP own d B baseRead raw coarse L component A c)
      (actualExplicitOutputBasisFiberJan02 key OP CP own d B baseRead raw coarse L component A e) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz he
  exact (Finset.disjoint_left.mp
    (actualExplicitComponentOutputSupport_disjointJan02 key OP CP own d
      B baseRead raw coarse L component hc hne))
    ((actualExplicitOutputBasisFiber_memJan02 key OP CP own d B baseRead raw coarse L component A c z).mp hz).2
    ((actualExplicitOutputBasisFiber_memJan02 key OP CP own d B baseRead raw coarse L component A e z).mp he).2

/-- An arbitrary supported allocation to the actual selected
components is necessarily the canonical fiber. This does not sum
over owner allocations or introduce extra factorials. -/
theorem actualExplicitOutputBasisFiber_uniqueJan02
    (hc : ∀ r s, component r=component s ↔
      (actualOrdinaryProjectedComponents (fun v => D v) L).Reachable r s)
    (A : Finset Out) (F : Γ → Finset Out)
    (hA : ∀ z, z∈A ↔ ∃ c,z∈F c)
    (hF : ∀ c z, z∈F c → toNativeSite (actualOldComparisonUnderlyingCoord432 z).1 ∈ Q c)
    (c : Γ) :
    F c=actualExplicitOutputBasisFiberJan02 key OP CP own d B baseRead raw coarse L component A c := by
  classical
  ext z
  rw [actualExplicitOutputBasisFiber_memJan02]
  constructor
  · intro hz
    exact ⟨(hA z).mpr ⟨c,hz⟩,hF c z hz⟩
  · rintro ⟨hz,hzc⟩
    obtain ⟨e,he⟩ := (hA z).mp hz
    have hce : c=e := by
      by_contra hne
      exact (Finset.disjoint_left.mp
        (actualExplicitComponentOutputSupport_disjointJan02 key OP CP own d
          B baseRead raw coarse L component hc hne)) hzc (hF e z he)
    rwa [hce]

variable [LinearOrder Out]

/-- Actual original exterior basis coefficient nonzero implies
each requested signed output belongs to the selected open word.
This follows from actualCanonicalCoefficient and the exact
canonical sorting permutation, not an abstract support axiom. -/
theorem actualSelectedCanonicalOutput_memJan02 (word : List Out) (A : Finset Out)
    (h : actualOutputCoefficient A (openProduct (signedBasis Out) word) ≠ 0)
    (z : Out) (hz : z∈A) : z∈word := by
  classical
  rw [actualCanonicalCoefficient] at h
  cases he : actualCanonicalOpen word with
  | none => simp [he] at h
  | some q =>
    rcases q with ⟨s,w⟩
    have hw : w.toFinset=A := by
      by_contra hn
      simp [he,hn] at h
    have hz' : z∈w := by rwa [← hw,List.mem_toFinset] at hz
    exact (actualCanonicalOpenData word s w he).2.1.mem_iff.mp hz'

def actualSelectedOpenTargetJan02 (i : Fin n) : Option Out :=
  match d i with
  | .inl p => some p.1
  | _ => none

def actualSelectedOpenWordJan02 : List Out :=
  (List.finRange n).filterMap (actualSelectedOpenTargetJan02 key OP CP d)

/-- Every nonzero actual canonical output key of this selected
open word lies in one actual component support, so the canonical
allocation above exists, in addition to being unique. The original
selected scalar/record sign multiplies this word; if the scalar
vanishes the whole contribution is already zero. -/
theorem actualSelectedOutputSupport_coveredJan02 (A : Finset Out)
    (hn : actualOutputCoefficient A
      (openProduct (signedBasis Out) (actualSelectedOpenWordJan02 key OP CP d)) ≠ 0)
    (hown : ∀ i : Fin n, ∃ r, own (key i)=some r)
    (z : Out) (hz : z∈A) :
    ∃ c, toNativeSite (actualOldComparisonUnderlyingCoord432 z).1 ∈ Q c := by
  have hword := actualSelectedCanonicalOutput_memJan02 _ A hn z hz
  unfold actualSelectedOpenWordJan02 at hword
  obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hword
  obtain ⟨r,hr⟩ := hown i
  rcases hd : d i with p | ⟨p|p⟩
  · have hv : p.1=z := by simpa [actualSelectedOpenTargetJan02,hd] using he
    refine ⟨component r,?_⟩
    rw [← hv]
    exact actualExplicitSelectedOpen_component_supportJan02 key OP CP own d B baseRead raw coarse L
      component i r hr p hd
  · simp [actualSelectedOpenTargetJan02,hd] at he
  · simp [actualSelectedOpenTargetJan02,hd] at he

/-- Exact selected output allocation exists and is unique whenever
the actual selected scalar times its canonical open product contributes
to A. Nothing is chosen by an arbitrary assignment of color/spin
outputs to owners. -/
theorem actualSelectedOutputAllocation_existsUniqueJan02
    (hc : ∀ r s, component r=component s ↔
      (actualOrdinaryProjectedComponents (fun v => D v) L).Reachable r s)
    (A : Finset Out) (a : ℂ)
    (hn : actualOutputCoefficient A
      (a • openProduct (signedBasis Out) (actualSelectedOpenWordJan02 key OP CP d)) ≠ 0)
    (hown : ∀ i : Fin n, ∃ r, own (key i)=some r) :
    ∃! F : Γ → Finset Out, (∀ z, z∈A ↔ ∃ c,z∈F c) ∧
      (∀ c z, z∈F c → toNativeSite (actualOldComparisonUnderlyingCoord432 z).1 ∈ Q c) := by
  classical
  have hh : actualOutputCoefficient A
      (openProduct (signedBasis Out) (actualSelectedOpenWordJan02 key OP CP d)) ≠ 0 := by
    intro hz
    apply hn
    rw [map_smul,hz,smul_zero]
  let F := actualExplicitOutputBasisFiberJan02 key OP CP own d B baseRead raw coarse L component A
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨c,hc'⟩ := actualSelectedOutputSupport_coveredJan02 key OP CP own d
        B baseRead raw coarse L component A hh hown z hz
      exact ⟨c,(actualExplicitOutputBasisFiber_memJan02 key OP CP own d
        B baseRead raw coarse L component A c z).mpr ⟨hz,hc'⟩⟩
    · rintro ⟨c,hz⟩
      exact (actualExplicitOutputBasisFiber_memJan02 key OP CP own d
        B baseRead raw coarse L component A c z).mp hz |>.1
  · intro c z hz
    exact (actualExplicitOutputBasisFiber_memJan02 key OP CP own d
      B baseRead raw coarse L component A c z).mp hz |>.2
  · intro G hG
    funext c
    exact actualExplicitOutputBasisFiber_uniqueJan02 key OP CP own d B baseRead raw coarse L
      component hc A G hG.1 hG.2 c

/-! Direct actual physical generated payload receiver, using the
original assigned kernel product theorem, not an arbitrary exterior
word premise. Other source factors G are untouched. -/
local instance (i : Fin n) : Fintype (OpenOccurrence key OP i) := by
  letI : ∀ out : Out, Fintype (OP.Path (key i) out) :=
    fun out => OP.finite (key i) out
  infer_instance
local instance (i : Fin n) (j : K0) : Fintype (CP.Path (key i) j) :=
  CP.finite (key i) j

theorem actualSelectedGeneratedPayload_open_nonzeroJan02 (h : ℝ) (A : Finset Out)
    (hn : generatedActualPayload (openCoefficient key OP)
      (fun i j => pairCoefficient key CP i (key j)) (fun _ p => p.1) h A d ≠ 0) :
    actualOutputCoefficient A
      (openProduct (signedBasis Out) (actualSelectedOpenWordJan02 key OP CP d)) ≠ 0 := by
  classical
  intro hz
  apply hn
  unfold generatedActualPayload
  apply Finset.sum_eq_zero
  intro t ht
  by_cases hm : generatedMatch t d
  · unfold actualRecordPathRead markedSlotValue
    unfold generatedMatch at hm
    simp only [hm,if_true]
    rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
    have he : (fun i : Fin n => actualAssignedTarget (fun _ p => p.1) i (d i)) =
        actualSelectedOpenTargetJan02 key OP CP d := by
      funext i
      rcases d i with p | ⟨p|p⟩ <;> rfl
    rw [he,← actualSelectedOpenWordJan02,hz,smul_zero]
  · exact actualRecordPathMismatchZero (openCoefficient key OP)
      (fun i j => pairCoefficient key CP i (key j)) (fun _ p => p.1) h A t d hm

/-- Exact actual vector shape: the original generatedMatch mask
leaves its one original open word multiplied by the selected signed
scalar sum (at most one matching term by the original uniqueness).
This is important when a separately owned D postgraph word is
multiplied on its left. -/
theorem actualSelectedPathVector_scaledOpenWordJan02 (h : ℝ) :
    ∃ a : ℂ, actualPathAssignmentVector key OP CP h d =
      a • openProduct (signedBasis Out) (actualSelectedOpenWordJan02 key OP CP d) := by
  classical
  let a := ∑ t ∈ actualOrderedRecordRoster n,
    if generatedMatch t d then
      t.sign * ((List.finRange n).map (fun i =>
        actualAssignedCoeff (openCoefficient key OP)
          (fun i j => pairCoefficient key CP i (key j)) h i (d i))).prod
    else 0
  refine ⟨a,?_⟩
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out (actualPathAssignmentVector key OP CP h d) =
    actualOutputCoefficient out
      (a • openProduct (signedBasis Out) (actualSelectedOpenWordJan02 key OP CP d))
  rw [actualPathAssignmentVector_coeff,map_smul,smul_eq_mul]
  unfold generatedActualPayload a
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hm : generatedMatch t d
  · have he := hm
    unfold generatedMatch at he
    unfold actualRecordPathRead markedSlotValue
    simp only [he,if_true,hm]
    rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
    have hw : (fun i : Fin n => actualAssignedTarget (fun _ p => p.1) i (d i)) =
        actualSelectedOpenTargetJan02 key OP CP d := by
      funext i
      rcases d i with p | ⟨p|p⟩ <;> rfl
    rw [hw,← actualSelectedOpenWordJan02]
    rfl
  · rw [actualRecordPathMismatchZero (openCoefficient key OP)
      (fun i j => pairCoefficient key CP i (key j)) (fun _ p => p.1) h out t d hm]
    simp [hm]

/-- The nonzero contribution of the direct actual physical
path-assignment vector has one and only one actual coarse basis
allocation. No result about a separate exterior G factor follows
without its true component support registration. -/
theorem actualSelectedPathVectorOutputAllocation_existsUniqueJan02
    (hc : ∀ r s, component r=component s ↔
      (actualOrdinaryProjectedComponents (fun v => D v) L).Reachable r s)
    (A : Finset Out) (h : ℝ)
    (hn : actualOutputCoefficient A (actualPathAssignmentVector key OP CP h d) ≠ 0)
    (hown : ∀ i : Fin n, ∃ r, own (key i)=some r) :
    ∃! F : Γ → Finset Out, (∀ z, z∈A ↔ ∃ c,z∈F c) ∧
      (∀ c z, z∈F c → toNativeSite (actualOldComparisonUnderlyingCoord432 z).1 ∈ Q c) := by
  have hp : generatedActualPayload (openCoefficient key OP)
      (fun i j => pairCoefficient key CP i (key j)) (fun _ p => p.1) h A d ≠ 0 := by
    simpa only [actualPathAssignmentVector_coeff] using hn
  have hw := actualSelectedGeneratedPayload_open_nonzeroJan02 key OP CP d h A hp
  exact actualSelectedOutputAllocation_existsUniqueJan02 key OP CP own d B baseRead raw coarse L
    component hc A 1 (by simpa only [one_smul] using hw) hown

#print axioms Step17Source.Occupied.Marked.actualExplicitSelectedOpen_supportJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitSelectedCommonOpenSite_joinJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitSelectedCommonOpenSite_projectedJoinJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitComponentOutputSupport_disjointJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitOutputBasisFiber_disjointJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitOutputBasisFiber_uniqueJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedCanonicalOutput_memJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedOutputSupport_coveredJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedOutputAllocation_existsUniqueJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedGeneratedPayload_open_nonzeroJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPathVector_scaledOpenWordJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPathVectorOutputAllocation_existsUniqueJan02
end
end Step17Source.Occupied.Marked
