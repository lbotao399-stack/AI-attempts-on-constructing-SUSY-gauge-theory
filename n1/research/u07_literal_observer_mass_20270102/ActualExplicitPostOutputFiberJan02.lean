import ActualExplicitOutputFiberJan02
import OriginalActualWickSelectedFiberJan02
import ActualOldSelectedGraphScalarBasisPrice432
import ActualOldSelectedComponentPostReadRegistry432
import Mathlib.Tactic

/-!
Source-only candidate: literal actual D graph postoutput incidence
and full selected postword × physical Wick output allocation.
Closed SLog contributes scalar, not an extra exterior output. The two
actual D endpoint signed slots emit coarse site tokens before graph,
even when the selected path is an identity/zero-link occurrence.
These structural labels do not add a numerical gauge query, h factor
or selected post copy. The native current dependency closure has not
been replayed in this isolated strict lane.
-/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
  XuGap.ActualCanonicalOpenWord851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section

variable {N M : ℕ+} {Chart : Type}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "Read" => OldPhysicalRead (N:=N) (M:=M)
local notation "Out" => SignedSlot (Slot M.val)
variable [LinearOrder (Slot M.val)] [LinearOrder Out]
variable (DG SLog : ActualHeldPathFamily Chart (Slot M.val) (Slot M.val))

/-- The actual two exterior output letters of a selected D
graph occurrence. Closed SLog and other roles emit no letters. -/
def actualSelectedPostOutputWordJan02 :
    ActualOldSelectedPostRole432 DG SLog → List Out
  | none => []
  | some (.inl p) => [.inl p.1,.inr p.2.1]
  | some (.inr p) => []

/-- Add these actual literal output-site tokens before the projected
graph, to its genuine owner. If already supplied by original readBase
or graph reads, their support union is idempotent. No numerical
coefficient is introduced by appending the site token. -/
def actualSelectedPostOutputSiteReadsJan02
    (k : ActualOldSelectedPostRole432 DG SLog) : List Read :=
  (actualSelectedPostOutputWordJan02 DG SLog k).map
    (fun a => .coarseSite (actualOldComparisonUnderlyingCoord432 a).1)

theorem actualSelectedPostOutputSiteRead_memJan02
    (k : ActualOldSelectedPostRole432 DG SLog) (a : Out)
    (ha : a ∈ actualSelectedPostOutputWordJan02 DG SLog k) :
    (.coarseSite (actualOldComparisonUnderlyingCoord432 a).1:Read) ∈
      actualSelectedPostOutputSiteReadsJan02 (N:=N) DG SLog k :=
  List.mem_map.mpr ⟨a,ha,rfl⟩

/-- Exact integration adapter for the genuine D read registry.
The same indexed path retains its original read list, and both
literal graph output endpoints are appended before graph. When
used on each compared held/master chart the appended tokens
are identical because the two physical endpoint labels are fixed. -/
def actualDReadWithOutputSitesJan02
    (rD : ∀ i j, DG.shape.Path i j → List Read)
    (i j : Slot M.val) (p : DG.shape.Path i j) : List Read :=
  rD i j p ++ [.coarseSite i.1,.coarseSite j.1]

theorem actualSelectedPostRoleReads_withOutput_eqJan02
    (rD : ∀ i j, DG.shape.Path i j → List Read)
    (rS : ∀ i j, SLog.shape.Path i j → List Read)
    (k : ActualOldSelectedPostRole432 DG SLog) :
    actualOldSelectedPostRoleReads432 DG SLog
      (actualDReadWithOutputSitesJan02 (N:=N) DG rD) rS k =
      actualOldSelectedPostRoleReads432 DG SLog rD rS k ++
        actualSelectedPostOutputSiteReadsJan02 (N:=N) DG SLog k := by
  rcases k with _ | (p|p)
  · rfl
  · rfl
  · simp [actualOldSelectedPostRoleReads432,actualSelectedPostOutputSiteReadsJan02,
      actualSelectedPostOutputWordJan02]

theorem actualSelectedPostRoleReads_has_outputJan02
    (rD : ∀ i j, DG.shape.Path i j → List Read)
    (rS : ∀ i j, SLog.shape.Path i j → List Read)
    (k : ActualOldSelectedPostRole432 DG SLog) (a : Out)
    (ha : a∈actualSelectedPostOutputWordJan02 DG SLog k) :
    (.coarseSite (actualOldComparisonUnderlyingCoord432 a).1:Read)∈
      actualOldSelectedPostRoleReads432 DG SLog
        (actualDReadWithOutputSitesJan02 (N:=N) DG rD) rS k := by
  rw [actualSelectedPostRoleReads_withOutput_eqJan02]
  exact List.mem_append_right _
    (actualSelectedPostOutputSiteRead_memJan02 (N:=N) DG SLog k a ha)

def actualSelectedPostCoefficientJan02 (h : ℝ) (z : Chart) :
    ActualOldSelectedPostRole432 DG SLog → ℂ
  | none => 1
  | some (.inl p) => (h:ℂ)^2 * (DG.at z).coef p.1 p.2.1 p.2.2
  | some (.inr p) => (SLog.at z).coef p.1 p.1 p.2

/-- This is the existing actual post-role vector, with the same
original h² graph scalar, closed scalar and ordered endpoint pair. -/
theorem actualSelectedPostRoleValue_wordJan02 (h : ℝ) (z : Chart)
    (k : ActualOldSelectedPostRole432 DG SLog) :
    actualOldSelectedPostRoleValue432 DG SLog h z k =
      actualSelectedPostCoefficientJan02 DG SLog h z k •
        openProduct (signedBasis Out) (actualSelectedPostOutputWordJan02 DG SLog k) := by
  rcases k with _ | (p|p)
  · simp [actualOldSelectedPostRoleValue432,actualSelectedPostCoefficientJan02,
      actualSelectedPostOutputWordJan02,openProduct]
  · rfl
  · simp [actualOldSelectedPostRoleValue432,actualSelectedPostCoefficientJan02,
      actualSelectedPostOutputWordJan02,openProduct,actualClosedScalarOccurrence,
      Algebra.algebraMap_eq_smul_one]

theorem actualOutputOpenProduct_appendJan02 (u v : List Out) :
    openProduct (signedBasis Out) (u++v) =
      openProduct (signedBasis Out) u * openProduct (signedBasis Out) v := by
  induction u with
  | nil => simp [openProduct]
  | cons i u ih => rw [List.cons_append,openProduct,ih,openProduct,mul_assoc]

/-- All original selected post-role copies in exact numbered
order; no unrestricted graph exponentiation and no copying of d0. -/
theorem actualSelectedPostProduct_wordJan02 (h : ℝ) (z : Chart)
    (ks : List (ActualOldSelectedPostRole432 DG SLog)) :
    (ks.map (actualOldSelectedPostRoleValue432 DG SLog h z)).prod =
      (ks.map (actualSelectedPostCoefficientJan02 DG SLog h z)).prod •
        openProduct (signedBasis Out) (ks.flatMap (actualSelectedPostOutputWordJan02 DG SLog)) := by
  induction ks with
  | nil => simp [openProduct]
  | cons k ks ih =>
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons,
      actualSelectedPostRoleValue_wordJan02 DG SLog h z,ih,actualOutputOpenProduct_appendJan02,
      smul_mul_assoc,mul_smul_comm,smul_smul]

/-- Each original selected post role is EVEN: its D pair may
cross any selected exterior open word, including an odd marked
component, without an extra sign. A physical collision yields the
same exterior zero, not a new sign assumption. -/
theorem actualSelectedPostRole_commutesOpenJan02 (h : ℝ) (z : Chart)
    (k : ActualOldSelectedPostRole432 DG SLog) (w : List Out) :
    actualOldSelectedPostRoleValue432 DG SLog h z k *
      openProduct (signedBasis Out) w =
    openProduct (signedBasis Out) w *
      actualOldSelectedPostRoleValue432 DG SLog h z k := by
  rw [actualSelectedPostRoleValue_wordJan02 DG SLog h z k,
    smul_mul_assoc,mul_smul_comm]
  rcases k with _ | (p|p)
  · simp [actualSelectedPostOutputWordJan02,openProduct]
  · rw [actualSelectedPostOutputWordJan02,
      XuGap.OriginalActualWickSelectedFiberJan02.actualFiberPairWordEvenJan02]
  · simp [actualSelectedPostOutputWordJan02,openProduct]

theorem actualSelectedPostRole_commutesJan02 (h : ℝ) (z : Chart)
    (k l : ActualOldSelectedPostRole432 DG SLog) :
    actualOldSelectedPostRoleValue432 DG SLog h z k *
      actualOldSelectedPostRoleValue432 DG SLog h z l =
    actualOldSelectedPostRoleValue432 DG SLog h z l *
      actualOldSelectedPostRoleValue432 DG SLog h z k := by
  rw [actualSelectedPostRoleValue_wordJan02 DG SLog h z l,
    mul_smul_comm,smul_mul_assoc,actualSelectedPostRole_commutesOpenJan02]

/-- Exact permutation of the original postrole roster requires no
graded sign because all actual roles are even, not because their
gauge variables were declared independent. -/
theorem actualSelectedPostProduct_permJan02 (h : ℝ) (z : Chart)
    {ks ls : List (ActualOldSelectedPostRole432 DG SLog)} (hp : ks.Perm ls) :
    (ks.map (actualOldSelectedPostRoleValue432 DG SLog h z)).prod =
      (ls.map (actualOldSelectedPostRoleValue432 DG SLog h z)).prod := by
  induction hp with
  | nil => rfl
  | cons k h ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap k l rest =>
    simp only [List.map_cons,List.prod_cons,← mul_assoc]
    rw [actualSelectedPostRole_commutesJan02 DG SLog h z k l]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem actualSelectedPostProduct_groupJan02 (h : ℝ) (z : Chart)
    (ks : List (ActualOldSelectedPostRole432 DG SLog))
    (groups : List (List (ActualOldSelectedPostRole432 DG SLog)))
    (hp : ks.Perm groups.flatten) :
    (ks.map (actualOldSelectedPostRoleValue432 DG SLog h z)).prod =
      (groups.map (fun g => (g.map (actualOldSelectedPostRoleValue432 DG SLog h z)).prod)).prod := by
  rw [actualSelectedPostProduct_permJan02 DG SLog h z hp]
  induction groups with
  | nil => rfl
  | cons g gs ih => simp only [List.flatten_cons,List.map_append,List.prod_append,ih,
      List.map_cons,List.prod_cons]

/-! The complete selected original owner graph before graph
construction, with BOTH Wick explicit slot sites and separately
owned actual graph postoutput tokens in the base reads. -/
variable {Owner Γ : Type} [Fintype Owner] [DecidableEq Owner]
local notation "K0" => ActualSlots (Slot N.val)
variable {n : ℕ} (key : Fin n ↪ K0)
variable (OP : PathMatrix K0 Out) (CP : PathMatrix K0 K0)
variable (own : K0 → Option Owner) (d : ActualPhysicalAssignment key OP CP)
variable (B : Owner → ActualOrdinaryDecoratedRead N.val M.val)
variable (baseRead : Owner → List Read)
variable (raw : Owner → List Read → Finset (Link N.val))
variable (coarse : Owner → List Read → Finset (Link M.val))
variable (L : ℕ)
variable (component : Owner → Γ)
variable (postRole : Owner → ActualOldSelectedPostRole432 DG SLog)
local notation "rs" r=>baseRead r++actualExplicitInputOwnerSiteReadsJan02 key OP CP own d r
local notation "Decor" r=>
  actualOldOrdinaryDecorateOwnerRead432 (B r) (rs r) (raw r (rs r)) (coarse r (rs r))
local notation "Q" c =>
  actualExplicitComponentOutputSupportJan02 key OP CP own d B baseRead raw coarse L component c

/-- If the true original post endpoint read is included in the same
pregraph owner base (either already present or via the literal site
token helper above), every emitted post letter is supported in
that owner's original projected graph component. -/
theorem actualSelectedPostOutput_component_supportJan02
    (hpost : ∀ r a, a∈actualSelectedPostOutputWordJan02 DG SLog (postRole r) →
      (.coarseSite (actualOldComparisonUnderlyingCoord432 a).1:Read)∈baseRead r)
    (r : Owner) (a : Out)
    (ha : a∈actualSelectedPostOutputWordJan02 DG SLog (postRole r)) :
    toNativeSite (actualOldComparisonUnderlyingCoord432 a).1 ∈ Q (component r) := by
  classical
  unfold actualExplicitComponentOutputSupportJan02
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,?_⟩
  apply actualOldOrdinaryDecorateOwnerCoarseSite432
  exact List.mem_append_left _ (hpost r a ha)

local notation "PostOrder" order =>
  order.map postRole
local notation "PostWord" order =>
  (PostOrder order).flatMap (actualSelectedPostOutputWordJan02 DG SLog)

/-- Existence + uniqueness of the full combined output allocation
on this exact selected original post-role order, followed by the
actual selected physical Wick open word. The true external scalar
is not separately factored or paid. -/
theorem actualSelectedFullPostWickOutputAllocation_existsUniqueJan02
    (hc : ∀ r s, component r=component s ↔
      (actualOrdinaryProjectedComponents (fun r => Decor r) L).Reachable r s)
    (hpost : ∀ r a, a∈actualSelectedPostOutputWordJan02 DG SLog (postRole r) →
      (.coarseSite (actualOldComparisonUnderlyingCoord432 a).1:Read)∈baseRead r)
    (hown : ∀ i : Fin n, ∃ r, own (key i)=some r)
    (order : List Owner) (h : ℝ) (z : Chart) (A : Finset Out) (a : ℂ)
    (hn : actualOutputCoefficient A (a •
      (((PostOrder order).map (actualOldSelectedPostRoleValue432 DG SLog h z)).prod *
        actualPathAssignmentVector key OP CP h d)) ≠ 0) :
    ∃! F : Γ → Finset Out, (∀ x, x∈A ↔ ∃ c,x∈F c) ∧
      (∀ c x, x∈F c → toNativeSite (actualOldComparisonUnderlyingCoord432 x).1 ∈ Q c) := by
  classical
  obtain ⟨b,hW⟩ := actualSelectedPathVector_scaledOpenWordJan02 key OP CP d h
  rw [actualSelectedPostProduct_wordJan02 DG SLog h z,hW,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,←actualOutputOpenProduct_appendJan02,
    map_smul] at hn
  have hword : actualOutputCoefficient A (openProduct (signedBasis Out)
      (PostWord order ++ actualSelectedOpenWordJan02 key OP CP d)) ≠ 0 := by
    intro he
    apply hn
    rw [he,smul_zero]
  have hcover : ∀ x∈A, ∃ c,toNativeSite (actualOldComparisonUnderlyingCoord432 x).1 ∈ Q c := by
    intro x hx
    have hm := actualSelectedCanonicalOutput_memJan02 _ A hword x hx
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨k,hk,hxk⟩ := List.mem_flatMap.mp hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
      exact ⟨component r,actualSelectedPostOutput_component_supportJan02 DG SLog key OP CP own d
        B baseRead raw coarse L component postRole hpost r x hxk⟩
    · unfold actualSelectedOpenWordJan02 at hm
      obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hm
      obtain ⟨r,hr⟩ := hown i
      rcases hd : d i with p | ⟨p|p⟩
      · have hv : p.1=x := by simpa [actualSelectedOpenTargetJan02,hd] using he
        refine ⟨component r,?_⟩
        rw [← hv]
        exact actualExplicitSelectedOpen_component_supportJan02 key OP CP own d
          B baseRead raw coarse L component i r hr p hd
      · simp [actualSelectedOpenTargetJan02,hd] at he
      · simp [actualSelectedOpenTargetJan02,hd] at he
  let F := actualExplicitOutputBasisFiberJan02 key OP CP own d B baseRead raw coarse L component A
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c,hxc⟩ := hcover x hx
      exact ⟨c,(actualExplicitOutputBasisFiber_memJan02 key OP CP own d
        B baseRead raw coarse L component A c x).mpr ⟨hx,hxc⟩⟩
    · rintro ⟨c,hx⟩
      exact (actualExplicitOutputBasisFiber_memJan02 key OP CP own d
        B baseRead raw coarse L component A c x).mp hx |>.1
  · intro c x hx
    exact (actualExplicitOutputBasisFiber_memJan02 key OP CP own d
      B baseRead raw coarse L component A c x).mp hx |>.2
  · intro G hG
    funext c
    exact actualExplicitOutputBasisFiber_uniqueJan02 key OP CP own d B baseRead raw coarse L
      component hc A G hG.1 hG.2 c

#print axioms Step17Source.Occupied.Marked.actualSelectedPostOutputSiteRead_memJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostRoleReads_withOutput_eqJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostRoleReads_has_outputJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostRoleValue_wordJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostProduct_wordJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostRole_commutesOpenJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostProduct_permJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostProduct_groupJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedPostOutput_component_supportJan02
#print axioms Step17Source.Occupied.Marked.actualSelectedFullPostWickOutputAllocation_existsUniqueJan02
end
end Step17Source.Occupied.Marked
