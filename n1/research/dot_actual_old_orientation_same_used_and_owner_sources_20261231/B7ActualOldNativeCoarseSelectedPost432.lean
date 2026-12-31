import B7ActualOldChronologicalOneUsedGraphScalar432
import ActualOldSelectedComponentPostReadRegistry432
import ActualFiniteColorPathReadRegistry432

/-! Original old native coarse post-Wick path reentry.
Paper author Slot is Fin index, old native Slot is the actual
site/spin/color triple. Reindex once through exact same-cut
siteEquiv and existing author slotEquiv BEFORE selecting any
graph/scalar keys and before exterior multiplication. Thus the
selected native graph product lives in the same exterior space
as native incoming/old O/C and raw comparison. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open OriginalActualCompletePathMatrix948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open Paper.ActualAuthorGeneratedExteriorRead432
open scoped BigOperators
variable (M:ℕ+)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS" => XuGap.ActualFiniteSU2OverlapU01.Slot M.val
local notation "PS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot M

def actualOldNativeAuthorCoarseSlot432(cut:Paper.Lattice M):NS≃PS where
  toFun p:=Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M
    (siteEquiv M cut p.1,p.2.1,p.2.2)
  invFun i:=let p:Paper.Component M:=(Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M).symm i
    ((siteEquiv M cut).symm p.1,p.2.1,p.2.2)
  left_inv p:=by rcases p with ⟨x,s,c⟩; simp
  right_inv i:=by
    obtain ⟨⟨x,s,c⟩,rfl⟩:= (Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv M).surjective i
    simp

theorem actualOldNativeAuthorCoarseCentered432(cut:Paper.Lattice M)(p:NS):
    actualCoarseCenteredSlot cut (actualOldNativeAuthorCoarseSlot432 M cut p)=
      actualOldCenteredCoarseSlotEquiv432 M cut p:=by
  rcases p with ⟨x,s,c⟩
  simp [actualCoarseCenteredSlot,actualSpinSlotSplit,actualOldNativeAuthorCoarseSlot432,
    actualOldCenteredCoarseSlotEquiv432]

variable {Chart Read:Type}

/-- Root graph and closed trace have the same native endpoint
reindex, preserving all dependent paths, coefficients and weights. -/
def actualOldNativeCoarseHeldPath432(cut:Paper.Lattice M)
    (F:ActualHeldPathFamily Chart PS PS):ActualHeldPathFamily Chart NS NS where
  shape:=actualFinitePathReindex432 F.shape (actualOldNativeAuthorCoarseSlot432 M cut)
    (actualOldNativeAuthorCoarseSlot432 M cut)
  coeff z i j p:=F.coeff z (actualOldNativeAuthorCoarseSlot432 M cut i)
    (actualOldNativeAuthorCoarseSlot432 M cut j) p

def actualOldNativeCoarseHeldReads432(cut:Paper.Lattice M)
    (F:ActualHeldPathFamily Chart PS PS)
    (rF:ActualPathReadRegistry432 F.shape Read):
    ActualPathReadRegistry432 (actualOldNativeCoarseHeldPath432 M cut F).shape Read:=
  actualFinitePathReindexReads432 rF (actualOldNativeAuthorCoarseSlot432 M cut)
    (actualOldNativeAuthorCoarseSlot432 M cut)

theorem actualOldNativeCoarseHeldPath_at432(cut:Paper.Lattice M)
    (F:ActualHeldPathFamily Chart PS PS)(z:Chart):
    (actualOldNativeCoarseHeldPath432 M cut F).at z=
      actualFinitePathReindex432 (F.at z) (actualOldNativeAuthorCoarseSlot432 M cut)
        (actualOldNativeAuthorCoarseSlot432 M cut):=rfl

/-- Native selected post-Wick graph/scalar value. Use only the
original numbered component keys, no independent full graph
exponential; the original component factorial/divisor is paid
elsewhere. h=1 here leaves raw polynomial coefficients, and the
existing weighted receiver restores its own letter weights. -/
variable {N:ℕ+}{Old Seed K Optional:Type}
  [Fintype Old][DecidableEq Old][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder NS][DecidableEq NS][LinearOrder (EndLabel NS)]
variable (cut:Paper.Lattice M)(D SLog:ActualHeldPathFamily Chart PS PS)
local notation "Dn" => actualOldNativeCoarseHeldPath432 M cut D
local notation "Sn" => actualOldNativeCoarseHeldPath432 M cut SLog
local instance : Fintype (ActualPostGraphKey Dn.shape):=by
  letI:∀i j:NS,Fintype (Dn.shape.Path i j):=Dn.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Sn.shape):=by
  letI:∀i:NS,Fintype (Sn.shape.Path i i):=fun i=>Sn.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Dn.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Sn.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Dn.shape Sn.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

def actualOldNativeCoarseSelectedPostValue432(z:Chart):GraphExt NS:=
  actualLocalPostWickProduct (Dn.at z) (Sn.at z) mult N M L cutN Bset Kset O read c 1

def actualOldNativeCoarseSelectedPostPrice432
    (h:ℝ)(dp:ActualPostGraphKey Dn.shape→ℝ)(sp:ActualClosedScalarKey Sn.shape→ℝ):
    Finset (EndLabel NS)→ℝ:=
  actualOldSelectedComponentPostBasisPrice432 Dn Sn mult L cutN Bset Kset O read c h dp sp

/-- Exact first-incidence factorial on this very same native
selected component. This is not the later second-log n! or
restored packing multiplicity; callers must not multiply
an additional first-incidence weight. -/
def actualOldNativeCoarseSelectedFirstDivisor432(z:Chart):ℂ:=
  actualLocalFirstExponentDivisor (Dn.at z) (Sn.at z) mult N M L cutN Bset Kset O read c

theorem actualOldNativeCoarseSelectedFirstDivisor_exact432(z:Chart):
    actualOldNativeCoarseSelectedFirstDivisor432 M cut D SLog mult L cutN Bset Kset O read c z=
      ∏e:ActualStageExponentKey Dn.shape Sn.shape Old,
        ((actualIncomingCountAt N M L cutN mult Bset Kset O read e c).factorial:ℂ)⁻¹:=
  actualLocalFirstExponentDivisor_exact (Dn.at z) (Sn.at z) mult N M L cutN Bset Kset O read c

end
end Step17Source.Occupied.Marked
