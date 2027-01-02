import Paper.Step02
import ActualOldNativeRawFullBondLikelihoodReadLocal432
import ActualOldNativeSignedPhysicalFieldRead432
/-! Exact original Paper hard-two MID field declaration prefix
from Functional, before its later action/positivity clients. -/
namespace Paper
def fineSite {N : ℕ+} (x : Lattice N) : Lattice (N*2) := fun i => ((2*(x i).val+1 : ℕ) : ZMod (N*2 : ℕ+).val)
def fermionLinks {N : ℕ+} (U : GaugeField (N*2)) : GaugeField N :=
  fun e => U (fineSite e.1,e.2) * U (fineSite e.1+unitStep e.2,e.2)
end Paper
namespace Step17Source.Occupied.Reindex
noncomputable section
open Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator
open Paper
-- The notation below keeps the original source namespace distinct from Paper.
namespace Orig
end Orig
open XuGap.ActualSU2HaarU01 (mat)
variable (N : ℕ+)
instance : NeZero N.val := ⟨N.ne_zero⟩

abbrev SourceSite := XuGap.ActualFiniteSU2OverlapU01.Site N.val
abbrev SourceSlot := XuGap.ActualFiniteSU2OverlapU01.Slot N.val
abbrev SourceConfig := XuGap.ActualFiniteSU2OverlapU01.Config N.val

def coordinateEquiv : SourceSite N ≃ (Fin 4 → Fin N.val) where
  toFun := XuGap.ActualFiniteSU2OverlapU01.coord
  invFun := fun f => (f 0, f 1, f 2, f 3)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by intro f; funext i; fin_cases i <;> rfl

/-- The original seam lies on the last site. Shift every coordinate so that
it is exactly the owner seam, not an AP change in only one direction. -/
def siteEquiv (cut : Lattice N) : SourceSite N ≃ Lattice N :=
  (coordinateEquiv N).trans ((Equiv.piCongrRight fun _ => (ZMod.finEquiv N.val).toEquiv).trans
    (Equiv.addRight (cut + fun _ => 1)))

theorem site_apply (cut : Lattice N) (x : SourceSite N) (i : Fin 4) :
    siteEquiv N cut x i = ZMod.finEquiv N.val (XuGap.ActualFiniteSU2OverlapU01.coord x i) + cut i + 1 := by
  change ZMod.finEquiv N.val (XuGap.ActualFiniteSU2OverlapU01.coord x i) + (cut i + 1) = _
  abel
/-- Exact conversion of a Paper SU(2) link to the original group subtype. -/
def sourceLink (g : Paper.SU2) : XuGap.ActualSU2HaarU01.SU2 :=
  ⟨⟨g.val, (mem_specialUnitaryGroup_iff.mp g.property).1⟩,
    (mem_specialUnitaryGroup_iff.mp g.property).2⟩

@[simp] theorem sourceLink_mat (g : Paper.SU2) : mat (sourceLink g) = g.val := rfl

def sourceConfig (cut : Lattice N) (U : GaugeField N) : SourceConfig N :=
  fun l => sourceLink (U (siteEquiv N cut l.1,l.2))
theorem advance_coord (x : SourceSite N) (i j : Fin 4) :
    XuGap.ActualFiniteSU2OverlapU01.coord (XuGap.ActualFiniteSU2OverlapU01.advance x i) j =
    XuGap.ActualFiniteSU2OverlapU01.coord x j + if j=i then 1 else 0 := by
  rcases x with ⟨a,b,c,d⟩
  fin_cases i <;> fin_cases j <;> simp [XuGap.ActualFiniteSU2OverlapU01.coord,
    XuGap.ActualFiniteSU2OverlapU01.advance]

theorem advance_equal (cut : Lattice N) (x : SourceSite N) (i : Fin 4) :
    siteEquiv N cut (XuGap.ActualFiniteSU2OverlapU01.advance x i) = siteEquiv N cut x + unitStep i := by
  funext j
  rw [site_apply,Pi.add_apply,advance_coord,map_add,site_apply]
  by_cases e : j=i
  · subst j
    simp [unitStep]
    abel
  · simp [unitStep,e]
theorem actualFirstSourceLinkMul432(g k:Paper.SU2):
    sourceLink (g*k)=sourceLink g*sourceLink k:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  rfl
end
end Step17Source.Occupied.Reindex
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def actualFirstRawMIDConfig432(U:Paper.GaugeField (N*2)):Config N.val:=
  sourceConfig N cutN (Paper.fermionLinks U)
def actualFirstMIDHardReadList432(e:Link N.val):List (Link (N*2).val):=
  let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
  [(x,e.2),(advance x e.2,e.2)]
def actualFirstMIDHardReadSet432(e:Link N.val):Finset (Link (N*2).val):=
  (actualFirstMIDHardReadList432 N cutF cutN e).toFinset
theorem actualFirstMIDHardReadCard432(e:Link N.val):
    (actualFirstMIDHardReadSet432 N cutF cutN e).card≤2:=by
  exact (List.toFinset_card_le _).trans (by simp [actualFirstMIDHardReadList432])
theorem actualFirstMIDNativeLinkRead432(U:Paper.GaugeField (N*2))(e:Link N.val):
    let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
    let Ur:=sourceConfig (N*2) cutF U
    actualFirstRawMIDConfig432 N cutN U e=Ur (x,e.2)*Ur (advance x e.2,e.2):=by
  intro x Ur
  unfold actualFirstRawMIDConfig432 sourceConfig
  simp only [Paper.fermionLinks,Ur,sourceConfig,advance_equal,x,Equiv.apply_symm_apply]
  exact actualFirstSourceLinkMul432 _ _
theorem actualFirstMIDNativeLinkLocal432(U V:Paper.GaugeField (N*2))(e:Link N.val)
    (h:∀l∈actualFirstMIDHardReadSet432 N cutF cutN e,
      sourceConfig (N*2) cutF U l=sourceConfig (N*2) cutF V l):
    actualFirstRawMIDConfig432 N cutN U e=actualFirstRawMIDConfig432 N cutN V e:=by
  rw [actualFirstMIDNativeLinkRead432 N cutF cutN U e,
      actualFirstMIDNativeLinkRead432 N cutF cutN V e]
  apply congrArg₂ (·*·)
  · exact h _ (by
      unfold actualFirstMIDHardReadSet432
      apply List.mem_toFinset.mpr
      unfold actualFirstMIDHardReadList432
      exact List.Mem.head _)
  · exact h _ (by
      unfold actualFirstMIDHardReadSet432
      apply List.mem_toFinset.mpr
      unfold actualFirstMIDHardReadList432
      exact List.Mem.tail _ (List.Mem.head _))

variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

def actualFirstRawMIDPredictorReads432(e:Link M.val):Finset (Link (N*2).val):=by
  classical
  exact (actualOldNativeRawFullBondReads432 G e).biUnion
    (actualFirstMIDHardReadSet432 N cutF cutN)

theorem actualFirstRawMIDPredictorReadEq432(U V:Paper.GaugeField (N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)(e:Link M.val)
    (h:∀l∈actualFirstRawMIDPredictorReads432 N M cutF cutN G e,
      sourceConfig (N*2) cutF U l=sourceConfig (N*2) cutF V l):
    rawPredictor432 G (actualFirstRawMIDConfig432 N cutN U) a b hδ e=
    rawPredictor432 G (actualFirstRawMIDConfig432 N cutN V) a b hδ e:=by
  classical
  apply actualOldNativeRawFullPredictorLocal432
  intro l hl
  apply actualFirstMIDNativeLinkLocal432 N cutF cutN U V l
  intro q hq
  exact h q (Finset.mem_biUnion.mpr ⟨l,hl,hq⟩)

def actualFirstRawMIDLikelihoodReads432(key:Site M.val×Option (Fin 4)):Finset (Link (N*2).val):=by
  classical
  exact (actualOldNativeRawFullLikelihoodReads432 G key).biUnion
    (actualFirstMIDHardReadSet432 N cutF cutN)

theorem actualFirstRawMIDLikelihoodReadEq432(U V:Paper.GaugeField (N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(key:Site M.val×Option (Fin 4))
    (h:∀l∈actualFirstRawMIDLikelihoodReads432 N M cutF cutN G key,
      sourceConfig (N*2) cutF U l=sourceConfig (N*2) cutF V l):
    actualOldNativeRawReverseLikelihood432 G (actualFirstRawMIDConfig432 N cutN U) a b key=
    actualOldNativeRawReverseLikelihood432 G (actualFirstRawMIDConfig432 N cutN V) a b key:=by
  classical
  apply actualOldNativeRawFullLikelihoodLocal432
  intro l hl
  apply actualFirstMIDNativeLinkLocal432 N cutF cutN U V l
  intro q hq
  exact h q (Finset.mem_biUnion.mpr ⟨l,hl,hq⟩)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.Reindex.actualFirstSourceLinkMul432
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDHardReadCard432
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDNativeLinkRead432
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDNativeLinkLocal432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMIDPredictorReadEq432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMIDLikelihoodReadEq432

/-! Literal first signed raw physical stored map in the actual
hard 2N chart. Reconstruct old missing signed declaration prefix
from the archived exact center and positive/inverse stored formulas;
center is fineSite(centerMID), not the unrelated raw cut+1.
The actual output Q stays the same positive raw MID predictor. -/
namespace Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
theorem actualFirstSourceLinkOne432:sourceLink (1:Paper.SU2)=1:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  rfl
theorem actualFirstSourceLinkInv432(g:Paper.SU2):sourceLink g⁻¹=(sourceLink g)⁻¹:=by
  calc
    _=(sourceLink g)⁻¹*(sourceLink g*sourceLink g⁻¹):=by group
    _=_:=by rw [←actualFirstSourceLinkMul432,mul_inv_cancel,actualFirstSourceLinkOne432,mul_one]
end
end Step17Source.Occupied.Reindex
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option quotPrecheck false
abbrev ActualFirstSignedChannel432:=ActualOldNativeSignedPhysicalChannel432

def actualFirstSignedSite432{K:ℕ+}(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):Paper.Lattice K:=
  fun j=>let i:=h.1.symm j
    if h.2 i then x i else -(x i)

variable (N:ℕ+)
def actualFirstSignedFineSiteAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2)):Paper.Lattice (N*2):=
  Paper.fineSite center+actualFirstSignedSite432 h (x-Paper.fineSite center)

def actualFirstSignedFineStoredAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice (N*2)×Fin 4):Paper.Lattice (N*2)×Fin 4:=
  let y:=actualFirstSignedFineSiteAt432 N h center e.1
  let j:=h.1 e.2
  (if h.2 e.2 then y else y-Paper.unitStep j,j)

def actualFirstSignedFinePullFieldAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Paper.GaugeField (N*2)):Paper.GaugeField (N*2):=
  fun e=>if h.2 e.2 then U (actualFirstSignedFineStoredAt432 N h center e)
    else (U (actualFirstSignedFineStoredAt432 N h center e))⁻¹

local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)(h:ActualFirstSignedChannel432)

def actualFirstSignedFineNativeStored432(e:Link (N*2).val):Link (N*2).val:=
  let q:=actualFirstSignedFineStoredAt432 N h center (siteEquiv (N*2) cutF e.1,e.2)
  ((siteEquiv (N*2) cutF).symm q.1,q.2)

theorem actualFirstSignedFineNativeFieldRead432(U:Paper.GaugeField (N*2))(e:Link (N*2).val):
    sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h center U) e=
      if h.2 e.2 then sourceConfig (N*2) cutF U (actualFirstSignedFineNativeStored432 N cutF center h e)
      else (sourceConfig (N*2) cutF U (actualFirstSignedFineNativeStored432 N cutF center h e))⁻¹:=by
  by_cases hs:h.2 e.2
  · simp [sourceConfig,actualFirstSignedFinePullFieldAt432,actualFirstSignedFineNativeStored432,hs]
  · simp [sourceConfig,actualFirstSignedFinePullFieldAt432,actualFirstSignedFineNativeStored432,
      hs,actualFirstSourceLinkInv432]

theorem actualFirstSignedFineNativeFullReadEq432(U V:Paper.GaugeField (N*2))(S:Finset (Link (N*2).val))
    (hr:∀q∈S.image (actualFirstSignedFineNativeStored432 N cutF center h),
      sourceConfig (N*2) cutF U q=sourceConfig (N*2) cutF V q):
    ∀e∈S,sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h center U) e=
      sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h center V) e:=by
  intro e he
  have hread:=hr _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  simp only [actualFirstSignedFineNativeFieldRead432,hread]

variable (M:ℕ+)(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
def actualFirstSignedRawMIDPredictorReads432(e:Link M.val):Finset (Link (N*2).val):=
  actualFirstRawMIDPredictorReads432 N M cutF cutN G (actualOldNativeSignedPhysicalStored432 h e)
theorem actualFirstSignedRawMIDPredictorReadEq432(U V:Paper.GaugeField (N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)(e:Link M.val)
    (hr:∀q∈actualFirstSignedRawMIDPredictorReads432 N cutF h M cutN G e,
      sourceConfig (N*2) cutF U q=sourceConfig (N*2) cutF V q):
    actualOldNativeSignedPhysicalField432 h (rawPredictor432 G (actualFirstRawMIDConfig432 N cutN U) a b hδ) e=
    actualOldNativeSignedPhysicalField432 h (rawPredictor432 G (actualFirstRawMIDConfig432 N cutN V) a b hδ) e:=by
  apply actualOldNativeSignedPhysicalFieldReadEq432
  exact actualFirstRawMIDPredictorReadEq432 N M cutF cutN G U V a b hδ _ hr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFineNativeFieldRead432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFineNativeFullReadEq432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedRawMIDPredictorReadEq432
