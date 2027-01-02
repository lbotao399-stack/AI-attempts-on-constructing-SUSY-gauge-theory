import ActualExplicitMasterRegionChoicesJan02
import ActualOldComparisonOwnedOriginalRoster432
import B7ActualOldComparisonPickedRegionReadRoster432

/-! Cross-Used transport of the actual entire reverse ordered
regional word source. Preserve original numbered occurrence
positions, per-region raw and read lists, and literal first
same-sign owner. No coefficient-based comparison and no
numeric master coefficient used. Source-only native. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
variable {F Read Region Chart:Type}[Fintype F][DecidableEq F][LinearOrder F]
local notation "Row"=>List (SignedSlot F)×List Read
local notation "Entry"=>Region×Row
local notation "W"=>ActualOldPricedNumberedWord432 F Read Chart

/-- Literal ordered structural erasure of a single selected
word: retain all raw letters and every physical read. -/
def actualExplicitRegionWordEraseJan02(z:Chart)(w:W):Row:=
  (w.raw,(w.word z).reads)

def actualExplicitRegionListEraseJan02(z:Chart)
    (rs:List (Region×List W)):List (Region×List Row):=
  rs.map (fun r=>(r.1,r.2.map (actualExplicitRegionWordEraseJan02 z)))

/-- Exact original reverse/cartesian product on erased rows,
keeping every row occurrence (even if the row values coincide). -/
def actualExplicitRegionEraseExpansionJan02:
    List (Region×List Row)→List (List Entry)
  | []=>[[]]
  | (r,u)::rs=>u.flatMap fun t=>
      (actualExplicitRegionEraseExpansionJan02 rs).map (fun p=>(r,t)::p)

/-- Actual picked region registry, erased only after selecting
the original word. This is exactly the structural expansion
on the same ordered row occurrences. -/
theorem actualExplicitPickedRegionEraseJan02(z0 z:Chart)
    (rs:List (Region×List W)):
    (actualOldPickedRegionReadWordExpansion432 z0 rs).map
      (fun w=>w.picked.map (fun p=>(p.1,actualExplicitRegionWordEraseJan02 z p.2)))=
    actualExplicitRegionEraseExpansionJan02 (actualExplicitRegionListEraseJan02 z rs):=by
  induction rs with
  | nil=>rfl
  | cons k ks ih=>
    rcases k with ⟨r,u⟩
    simp only [actualOldPickedRegionReadWordExpansion432,
      actualExplicitRegionEraseExpansionJan02,actualExplicitRegionListEraseJan02,
      List.map_cons,List.map_flatMap,List.flatMap_map,List.map_map]
    apply List.flatMap_congr_left
    intro t _
    simpa [actualOldPickedRegionReadWordJoin432,List.map_map,Function.comp_def] using
      congrArg (List.map (fun p=>(r,actualExplicitRegionWordEraseJan02 z t)::p)) ih

/-- Literal original owner-tagged raw list before CAR. The
ordinary owned expansion gives the same ordered letters as
the structural picked expansion. This determines even a
deleted letter's original region. -/
theorem actualExplicitOwnedRegionLettersJan02(z0 z:Chart)
    (rs:List (Region×List W)):
    (actualOldOwnedPricedDuhamelExpansion432 z0 rs).map (·.letters)=
    (actualExplicitRegionEraseExpansionJan02 (actualExplicitRegionListEraseJan02 z rs)).map
      (fun w=>w.flatMap (fun p=>p.2.1.map (fun a=>(p.1,a)))):=by
  induction rs with
  | nil=>rfl
  | cons k ks ih=>
    rcases k with ⟨r,u⟩
    simp only [actualOldOwnedPricedDuhamelExpansion432,
      actualExplicitRegionEraseExpansionJan02,actualExplicitRegionListEraseJan02,
      List.map_cons,List.map_flatMap,List.flatMap_map,List.map_map]
    apply List.flatMap_congr_left
    intro t _
    simpa [actualOldOwnedPricedWordJoin432,actualOldOwnedPricedWord432,
      actualExplicitRegionWordEraseJan02,List.map_map,Function.comp_def] using
      congrArg (List.map (fun p=>t.raw.map (fun a=>(r,a))++p)) ih

/-- Distinct actual master and physical charts, exact same
structural original row registry. Therefore their complete
picked and owned lists coincide ordinal by ordinal. -/
variable {Chart':Type}
variable (z0 z:Chart)(y0 y:Chart')
variable (r0:List (Region×List W))
variable (r1:List (Region×List (ActualOldPricedNumberedWord432 F Read Chart')))
variable (hRows:actualExplicitRegionListEraseJan02 z r0=actualExplicitRegionListEraseJan02 y r1)

theorem actualExplicitCrossUsedPickedJan02:
    (actualOldPickedRegionReadWordExpansion432 z0 r0.reverse).map
      (fun w=>w.picked.map (fun p=>(p.1,actualExplicitRegionWordEraseJan02 z p.2)))=
    (actualOldPickedRegionReadWordExpansion432 y0 r1.reverse).map
      (fun w=>w.picked.map (fun p=>(p.1,actualExplicitRegionWordEraseJan02 y p.2))):=by
  rw [actualExplicitPickedRegionEraseJan02,actualExplicitPickedRegionEraseJan02]
  simpa [actualExplicitRegionListEraseJan02,List.map_reverse] using
    congrArg (fun rs=>actualExplicitRegionEraseExpansionJan02 rs.reverse) hRows

theorem actualExplicitCrossUsedOwnedJan02:
    (actualOldOwnedPricedDuhamelExpansion432 z0 r0.reverse).map (·.letters)=
    (actualOldOwnedPricedDuhamelExpansion432 y0 r1.reverse).map (·.letters):=by
  rw [actualExplicitOwnedRegionLettersJan02 z0 z,actualExplicitOwnedRegionLettersJan02 y0 y]
  simpa [actualExplicitRegionListEraseJan02,List.map_reverse] using
    congrArg (fun rs=>(actualExplicitRegionEraseExpansionJan02 rs.reverse).map
      (fun w=>w.flatMap (fun p=>p.2.1.map (fun a=>(p.1,a))))) hRows

section NativePicked
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>XuGap.ActualFiniteSU2OverlapU01.Slot N.val
local notation "ORead"=>OldPhysicalRead (N:=N)(M:=M)
variable [LinearOrder FS][DecidableEq Region]
variable (master:List (Region×List (ActualOldPricedNumberedWord432 FS ORead Unit)))
variable (physical:List (Region×List (ActualOldPricedNumberedWord432 FS ORead Chart)))
variable (base z:Chart)
variable (h:actualExplicitRegionListEraseJan02 () master=
  actualExplicitRegionListEraseJan02 z physical)
local notation "LM"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) () (master.map Prod.snd)
local notation "LP"=>actualOldDressedCommonChartWords432 (N:=N)(M:=M) base (physical.map Prod.snd)

theorem actualExplicitMasterRegionCountJan02:LM.count=LP.count:=by
  have hh:=congrArg List.length
    (actualExplicitCrossUsedPickedJan02 () () base z master physical h)
  simpa [actualOldPickedRegionReadWordLength432] using hh

def actualExplicitMasterRegionIndexJan02(i:Fin LP.count):Fin LM.count:=
  ⟨i.val,(actualExplicitMasterRegionCountJan02 master physical base z h).symm ▸ i.isLt⟩

theorem actualExplicitMasterRegionPickedAtJan02(i:Fin LP.count):
    (actualOldPickedRegionReadWordAt432 () master (actualExplicitMasterRegionIndexJan02 master physical base z h i)).picked.map
      (fun p=>(p.1,actualExplicitRegionWordEraseJan02 () p.2))=
    (actualOldPickedRegionReadWordAt432 base physical i).picked.map
      (fun p=>(p.1,actualExplicitRegionWordEraseJan02 z p.2)):=by
  have he:=congrArg (fun l=>l[i.val]?)
    (actualExplicitCrossUsedPickedJan02 () () base z master physical h)
  simpa [actualOldPickedRegionReadWordAt432,actualExplicitMasterRegionIndexJan02,
    List.getElem?_map,actualOldPickedRegionReadWordLength432,i.isLt,
    actualExplicitMasterRegionCountJan02 master physical base z h] using he

theorem actualExplicitMasterRegionOwnedAtJan02(i:Fin LP.count):
    (actualOldComparisonOwnedRosterAt432 () master (actualExplicitMasterRegionIndexJan02 master physical base z h i)).letters=
    (actualOldComparisonOwnedRosterAt432 base physical i).letters:=by
  have he:=congrArg (fun l=>l[i.val]?)
    (actualExplicitCrossUsedOwnedJan02 () () base z master physical h)
  simpa [actualOldComparisonOwnedRosterAt432,actualExplicitMasterRegionIndexJan02,
    List.getElem?_map,actualOldComparisonOwnedRosterLength432,i.isLt,
    actualExplicitMasterRegionCountJan02 master physical base z h] using he

/-- Every original per-region complete picked read list is
the exact master list at this fixed original product ordinal. -/
theorem actualExplicitMasterComparisonReadsJan02(i:Fin LP.count)(r:Region):
    actualOldSelectedComparisonRegionReads432 () master
      (actualExplicitMasterRegionIndexJan02 master physical base z h i) r ()=
    actualOldSelectedComparisonRegionReads432 base physical i r z:=by
  have he:=congrArg (fun ls=>(ls.filter (fun p=>p.1=r)).flatMap (fun p=>p.2.2))
    (actualExplicitMasterRegionPickedAtJan02 master physical base z h i)
  simpa [actualOldSelectedComparisonRegionReads432,actualExplicitRegionWordEraseJan02,
    List.filter_map,List.flatMap_map,Function.comp_def] using he

end NativePicked

end Step17Source.Occupied.Marked
