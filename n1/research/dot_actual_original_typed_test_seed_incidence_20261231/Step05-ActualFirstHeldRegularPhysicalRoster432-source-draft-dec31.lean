import Step05ActualFirstHeldMandatoryPhysicalPrValues432

/-! Original broad chart and Haar physical link roster is the actual
full selected active link projection. Each of the three color
coordinates is one link's chart, never one factor per color. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstHeldRegularPhysicalRoster432
    (A:ActualFirstHeldPhysicalCoordinates N I R):Finset (Link (N*2).val):=
  A.w.active.image Prod.fst

theorem actualFirstHeldRegularPhysicalRoster_mem432
    (A:ActualFirstHeldPhysicalCoordinates N I R)(e:Link (N*2).val):
    e∈actualFirstHeldRegularPhysicalRoster432 A↔
      ∃c:Fin 3,(e,c)∈A.w.active := by
  classical
  unfold actualFirstHeldRegularPhysicalRoster432
  constructor
  · intro h
    obtain ⟨⟨e',c⟩,hc,he⟩:=Finset.mem_image.mp h
    change e'=e at he
    subst e'
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩
    exact Finset.mem_image.mpr ⟨(e,c),hc,rfl⟩

theorem actualFirstHeldRegularPhysicalRoster_loc432
    (A:ActualFirstHeldPhysicalCoordinates N I R)(i:I):
    (A.w.loc i).1∈actualFirstHeldRegularPhysicalRoster432 A := by
  exact Finset.mem_image.mpr ⟨A.w.loc i,A.w.live i,rfl⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldRegularPhysicalRoster_mem432
