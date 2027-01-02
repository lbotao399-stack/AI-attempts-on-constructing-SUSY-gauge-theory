import ActualExplicitMasterShapeJan02
import ActualOldLaterResolvedWickCommonRead432
import B7ActualOldNativeCoarseSelectedPost432

/-! One immutable actual kept master labels; numerical base and
all other held values come from the true physical B0 and Bz.
Only the master→physical-zero shape is chosen. The master→z
map is DEFINED as this map followed by the actual physical
zero→z agreement. Hence no independent atlas coherence
assumption or fake master numeric coefficient is used.
Source-only pending full native imports. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948

section Countable
variable {I J K L Read:Type}
variable {A B C:ActualCountableColorPath I J Read}{agree:Read→Prop}
variable (M:ActualCountablePathReadAgreement432 A B (fun _=>False))
variable (H:ActualCountablePathReadAgreement432 B C agree)

/-- Composition through the actual numeric base. A false
agreement on master→base does not assert physical coefficient
equality. Its only conditional numeric use here is constant
read-free paths; actual held numeric equality is H. -/
def actualExplicitMasterComposedReadJan02:
    ActualCountablePathReadAgreement432 A C (fun _=>False) where
  shape i j:=(M.shape i j).trans (H.shape i j)
  sameLift i j p:=(M.sameLift i j p).trans (H.sameLift i j (M.shape i j p))
  sameReads i j p:=(M.sameReads i j p).trans (H.sameReads i j (M.shape i j p))
  sameWeight i j p:=(M.sameWeight i j p).trans (H.sameWeight i j (M.shape i j p))
  coefficient i j p hp:=(M.coefficient i j p hp).trans
    (H.coefficient i j (M.shape i j p) (fun e he=>False.elim
      (hp e ((M.sameReads i j p).symm ▸ he))))

variable (keep:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:L≃J×Fin 3)
local notation "B0"=>actualOldResolvedColorChartPath432 A B M.shape keep f g
local notation "Bz"=>actualOldResolvedColorChartPath432 A C
  (actualExplicitMasterComposedReadJan02 M H).shape keep f g

/-- Both finite banks use the literal master retained subtype,
but actual physical coefficients, not a coefficient from A.
The physical held agreement H is applied exactly at the
master→B0 path, then the composed map reaches its Bz path. -/
def actualExplicitMasterFiniteReadJan02:
    ActualFinitePathReadAgreement432 B0.reads Bz.reads agree where
  shape _ _:=Equiv.refl _
  reads i j p:=by
    change B.reads (f i).1 (g j).1 (M.shape _ _ p.val)=
      C.reads (f i).1 (g j).1 (H.shape _ _ (M.shape _ _ p.val))
    exact H.sameReads _ _ _
  weight i j p:=by
    change B.weight (f i).1 (g j).1 (M.shape _ _ p.val)=
      C.weight (f i).1 (g j).1 (H.shape _ _ (M.shape _ _ p.val))
    exact H.sameWeight _ _ _
  coeff i j p hp:=by
    change B.coeff (f i).1 (g j).1 (M.shape _ _ p.val) (f i).2 (g j).2=
      C.coeff (f i).1 (g j).1 (H.shape _ _ (M.shape _ _ p.val)) (f i).2 (g j).2
    exact congrArg (fun X=>X (f i).2 (g j).2) (H.coefficient _ _ (M.shape _ _ p.val) hp)
end Countable

section HeldFamily
variable {I J K L Read Chart:Type}
variable (A:ActualCountableColorPath I J Read)(B:Chart→ActualCountableColorPath I J Read)
variable (z0:Chart)(agree:Chart→Read→Prop)
variable (M:ActualCountablePathReadAgreement432 A (B z0) (fun _=>False))
variable (H:∀z,ActualCountablePathReadAgreement432 (B z0) (B z) (agree z))
variable (keep:∀i j,Finset (A.Path i j))(f:K≃I×Fin 3)(g:L≃J×Fin 3)
local notation "R0"=>actualOldResolvedColorChartPath432 A (B z0) M.shape keep f g
local notation "R" z=>actualOldResolvedColorChartPath432 A (B z)
  (actualExplicitMasterComposedReadJan02 M (H z)).shape keep f g

/-- The master shape bank stores physical B0 coefficient values.
All held values are physical Bz reads on exactly its labels. -/
def actualExplicitMasterHeldFamilyJan02:ActualHeldPathFamily Chart K L where
  shape:=R0.bank
  coeff z i j p:=(R z).bank.coef i j p

def actualExplicitMasterHeldReadsJan02:
    ActualPathReadRegistry432 (actualExplicitMasterHeldFamilyJan02 A B z0 agree M H keep f g).shape Read:=
  R0.reads

theorem actualExplicitMasterHeldReadsSourceJan02 (i:K)(j:L)(p:R0.bank.Path i j):
    R0.reads i j p=(actualOldResolvedColorPath432 A keep f g).reads i j p:=by
  exact (actualOldResolvedColorChartReads432 M keep f g i j p).symm

theorem actualExplicitMasterHeldReadsPhysicalJan02(z:Chart)(i:K)(j:L)(p:R0.bank.Path i j):
    R0.reads i j p=(R z).reads i j p:=
  (actualExplicitMasterFiniteReadJan02 M (H z) keep f g).reads i j p

end HeldFamily

section CoarseSlot
variable (M:ℕ+)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
def actualExplicitMasterAuthorCoarseEquivJan02(cut:Paper.Lattice M):
    PS≃SpinSite M×Fin 3:=
  (actualOldNativeAuthorCoarseSlot432 M cut).symm.trans
    (actualOldCenteredCoarseSlotEquiv432 M cut)

theorem actualExplicitMasterAuthorCoarseSameJan02(cut:Paper.Lattice M)(p:PS):
    actualExplicitMasterAuthorCoarseEquivJan02 M cut p=actualCoarseCenteredSlot cut p:=by
  have h:=actualOldNativeAuthorCoarseCentered432 M cut
    ((actualOldNativeAuthorCoarseSlot432 M cut).symm p)
  simpa [actualExplicitMasterAuthorCoarseEquivJan02] using h.symm
end CoarseSlot

section Wick
variable {N M:ℕ+}{Read:Type}
variable {A B C:ActualPhysicalWickPrimitiveBank N M Read}{agree:Read→Prop}
variable (m:ActualPhysicalWickReadAgreement432 A B (fun _=>False))
variable (h:ActualPhysicalWickReadAgreement432 B C agree)

def actualExplicitMasterWickComposedReadJan02:
    ActualPhysicalWickReadAgreement432 A C (fun _=>False):=
  ⟨actualExplicitMasterComposedReadJan02 m.plus h.plus,
    actualExplicitMasterComposedReadJan02 m.J h.J,
    actualExplicitMasterComposedReadJan02 m.minus h.minus,
    actualExplicitMasterComposedReadJan02 m.P h.P,
    actualExplicitMasterComposedReadJan02 m.Pc h.Pc,
    actualExplicitMasterComposedReadJan02 m.M0 h.M0,
    actualExplicitMasterComposedReadJan02 m.Mc h.Mc,
    actualExplicitMasterComposedReadJan02 m.Ep h.Ep,
    actualExplicitMasterComposedReadJan02 m.Eh h.Eh⟩

variable (L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (keep:ActualOldPrimitiveFiniteSelection432 N M A)
local notation "f"=>actualOldCenteredFineSlotEquiv432 N L cutF
local notation "g"=>actualOldCenteredCoarseSlotEquiv432 M cutC

/-- The actual nine physical bank fields have the same master
keep, with coefficient and read agreement from actual B→C.
This supplies the literal original O/C physical consumer. -/
def actualExplicitMasterResolvedWickAgreementJan02:
    ActualOldResolvedWickReadAgreement432
      (actualOldResolveWickOnChart432 L cutF cutC m keep)
      (actualOldResolveWickOnChart432 L cutF cutC (actualExplicitMasterWickComposedReadJan02 m h) keep)
      agree:=
  ⟨actualExplicitMasterFiniteReadJan02 m.plus h.plus keep.Pplus f f,
    actualExplicitMasterFiniteReadJan02 m.J h.J keep.J f f,
    actualExplicitMasterFiniteReadJan02 m.minus h.minus keep.Pminus f f,
    actualExplicitMasterFiniteReadJan02 m.P h.P keep.P f f,
    actualExplicitMasterFiniteReadJan02 m.Pc h.Pc keep.Pc f f,
    actualExplicitMasterFiniteReadJan02 m.M0 h.M0 keep.M0 f f,
    actualExplicitMasterFiniteReadJan02 m.Mc h.Mc keep.Mc f f,
    actualExplicitMasterFiniteReadJan02 m.Ep h.Ep keep.Ep g f,
    actualExplicitMasterFiniteReadJan02 m.Eh h.Eh keep.Eh f g⟩

end Wick
end Step17Source.Occupied.Marked
