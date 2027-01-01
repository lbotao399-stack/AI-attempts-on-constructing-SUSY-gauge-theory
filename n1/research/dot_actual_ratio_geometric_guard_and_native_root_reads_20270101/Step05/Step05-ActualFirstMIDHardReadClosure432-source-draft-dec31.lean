import Step05ActualFirstHardMIDNativeTileChord432

/-! Literal actual first MID link numerical reads are the TWO
raw physical hard half-links, under the actual cuts. The list
respects traversal order; set closure for the held marginal
does not determine the numerical path or choice of projector. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstMIDHardReadList432(e:Link N.val):List(Link(N*2).val):=
  let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
  [(x,e.2),(advance x e.2,e.2)]

def actualFirstMIDHardReadSet432(e:Link N.val):Finset(Link(N*2).val):=
  (actualFirstMIDHardReadList432 N cutF cutN e).toFinset

theorem actualFirstMIDHardReadCard432(e:Link N.val):
    (actualFirstMIDHardReadSet432 N cutF cutN e).card≤2:=by
  exact (List.toFinset_card_le _).trans (by simp [actualFirstMIDHardReadList432])

theorem actualFirstMIDNativeLinkRead432(U:Paper.GaugeField(N*2))(e:Link N.val):
    let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
    let Ur:=sourceConfig (N*2) cutF U
    actualFirstRawMIDConfig432 N cutN U e=Ur(x,e.2)*Ur(advance x e.2,e.2):=by
  intro x Ur
  unfold actualFirstRawMIDConfig432 sourceConfig
  let eq:=HeldHaar.ownerSourceMulEquiv
  change eq ((Paper.fermionLinks U) (siteEquiv N cutN e.1,e.2))=_
  simp only [Paper.fermionLinks,Ur,sourceConfig,advance_equal,x,Equiv.apply_symm_apply]
  exact eq.map_mul _ _

theorem actualFirstMIDNativeLinkLocal432(U V:Paper.GaugeField(N*2))(e:Link N.val)
    (h:∀l∈actualFirstMIDHardReadSet432 N cutF cutN e,
      sourceConfig (N*2) cutF U l=sourceConfig (N*2) cutF V l):
    actualFirstRawMIDConfig432 N cutN U e=actualFirstRawMIDConfig432 N cutN V e:=by
  rw [actualFirstMIDNativeLinkRead432 N cutF cutN U e,
      actualFirstMIDNativeLinkRead432 N cutF cutN V e]
  apply congrArg₂ (·*·)
  · exact h _ (by simp [actualFirstMIDHardReadSet432,actualFirstMIDHardReadList432])
  · exact h _ (by simp [actualFirstMIDHardReadSet432,actualFirstMIDHardReadList432])

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDNativeLinkLocal432
