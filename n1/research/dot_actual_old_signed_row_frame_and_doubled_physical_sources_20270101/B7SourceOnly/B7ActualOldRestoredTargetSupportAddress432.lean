import B7ActualOldCompletedTargetSupportAddress432
import OriginalActualFlaggedCorrectionOwner851

/-! Exact target output addresses from the actual original
second connected regular tuple and restored owner support.
Only physical shape, not a new connected coefficient or
assignment of an arbitrary owner. Source-only. -/
namespace Step17Source.Occupied.Marked
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFlaggedCorrectionOwner851
noncomputable section
variable (n:YM.Lattice.Side)
local notation "M"=>More n
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "S"=>NativeSite M.val
variable {Label ExtLabel Out:Type}[Fintype Label][DecidableEq Label]
  [Fintype ExtLabel][DecidableEq ExtLabel][LinearOrder ExtLabel]
  [Fintype Out][LinearOrder Out]
variable (Γ:Label→ActualIntegratedFullActivity (Site:=S)(ExtLabel:=ExtLabel)(Out:=Out))

/-- True second-log regular output support, already after
actual outer completion of all constituent Γ. The actual
original output source root is part of its fixed label. -/
def actualOldRegularTupleTargetHub432 {H:ℕ}(a:ActualFullRegularTuple Γ H)
    (root:S)(hroot:root∈actualFullRegularRootedSupport Γ a):Hub n:=
  ⟨(root,actualFullRegularRootedSupport Γ a),hroot⟩

theorem actualOldRegularTupleTargetCoverMass432 {H:ℕ}(a:ActualFullRegularTuple Γ H)
    (root:S)(hroot:root∈actualFullRegularRootedSupport Γ a)(p:YM.RG.BudgetPoint)(v:ℝ):
    p.mass (actualOldRegularTupleTargetHub432 n Γ a root hroot).val.2 v=
      p.mass (actualFullRegularRootedSupport Γ a) v:=rfl

variable {F R:Type}[Fintype F][Fintype R]
variable (B:F→Finset S)(C:R→Finset S)(m:R→ℕ)(J:F→Finset S)
local notation "Owner"=>RestoredOwner B C m

/-- Exact old physical restoration owner union and flags;
finite support conversion is solely the fixed finite site
universe. Every owner has a true original flagged source. -/
def actualOldRestoredTargetSupport432(A:Owner):Finset S:=by
  classical exact (Finset.univ.filter fun x=>x∈restoredSupport B C m A)

def actualOldRestoredTargetFlags432(A:Owner):Finset S:=by
  classical exact (Finset.univ.filter fun x=>x∈assignedRestoredFlags B C m J A)

theorem actualOldRestoredTargetFlagsSubset432(A:Owner)(hsub:∀f,J f⊆B f):
    actualOldRestoredTargetFlags432 n B C m J A⊆actualOldRestoredTargetSupport432 n B C m A:=by
  classical
  intro x hx
  obtain ⟨f,hf,hx⟩:=(Finset.mem_filter.mp hx).2
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,.inl f,hf,hsub f hx⟩

theorem actualOldRestoredTargetFlagsNonempty432(A:Owner)(hJ:∀f,(J f).Nonempty):
    (actualOldRestoredTargetFlags432 n B C m J A).Nonempty:=by
  classical
  obtain ⟨f,hf⟩:=actualRestoredOwnerHasFlag B C m A
  obtain ⟨x,hx⟩:=hJ f
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,hf,hx⟩⟩

def actualOldRestoredOwnerTargetForce432(A:Owner)(o:S)
    (ho:o∈actualOldRestoredTargetSupport432 n B C m A)
    (hsub:∀f,J f⊆B f)(hJ:∀f,(J f).Nonempty):Force n:=
  ⟨(⟨(o,actualOldRestoredTargetSupport432 n B C m A),ho⟩,
    actualOldRestoredTargetFlags432 n B C m J A),
    actualOldRestoredTargetFlagsNonempty432 n B C m J A hJ,
    actualOldRestoredTargetFlagsSubset432 n B C m J A hsub⟩

theorem actualOldRestoredOwnerTargetFinalFlag432(A:Owner)(flags:Finset S)
    (hsub:∀f,J f⊆B f)(hcover:∀x,x∈flags↔∃f,x∈J f):
    flags∩actualOldRestoredTargetSupport432 n B C m A=
      actualOldRestoredTargetFlags432 n B C m J A:=by
  classical
  ext x
  simpa [actualOldRestoredTargetSupport432,actualOldRestoredTargetFlags432] using
    (Set.ext_iff.mp (actualFinalFlagPredicate B C m J flags A hsub hcover) x)

end
end Step17Source.Occupied.Marked
