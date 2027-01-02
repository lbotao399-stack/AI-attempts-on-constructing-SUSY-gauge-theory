import Paper.Step02
import XuGap.ActualFiniteSU2OverlapU01
import XuGap.ActualSU2HaarU01
/-! Exact literal declaration prefix from B7 strict raw MID source.
The only change within prefix is removal of unused raw predictor
namespace open. This isolated split avoids importing the complete
selected raw likelihood/read locality graph. Never coimport its
unsplit original declaration ecology. -/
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
open XuGap XuGap.ActualFiniteSU2OverlapU01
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

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDNativeLinkRead432
