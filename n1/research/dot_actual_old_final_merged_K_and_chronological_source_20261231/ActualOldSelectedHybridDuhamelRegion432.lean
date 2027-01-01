import ActualOldSameBareDuhamelPath432
import ActualComparisonHybridLinkReads432

/-! Direct actual old first numerical comparison region from
the SAME held X and independently repaired Vstar. Actual
chronological hybrid field and genuine regionOf queries are
existing original Regions(1) donor. The actual selected P
sign part uses same translated cut/path source as P0/P1.
Each read retains BOTH region membership/priority/negative
test callback and its selected physical X or Vstar role. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{Read:Type}{q:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldHybridSignReadMap432
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (e:ActualMidStoredLink432 N):List Read:=
  query e++(match regionOf e with
    | none=>rX e
    | some r=>if r.val<stage then rVs e else rX e)

/-- Exact actual same bare numerical source on a successive
hybrid field. Physical cut is shifted ONCE with the true
old centered fine coordinates. -/
def actualOldHybridSignBank432
    (L:ℕ)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(stage:ℕ)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldSameBareSignPartBank432 (actualCenteredFineCut N L cutF)
    (actualHybridMidField432 X Vstar regionOf stage)
    (actualOldHybridSignReadMap432 rX rVs query regionOf stage) 1 a

/-- Actual fixed selected newest/older finite path labels.
All numerical read roles depend on the true fixed original
hybrid region record, not a zero coefficient or new tree. -/
def actualOldHybridRegionNewest432
    (L:ℕ)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (keep:∀i l,Finset ((actualOldHybridSignBank432 L cutF X Vstar regionOf (j.val+1)
      rX rVs query a).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorPath432
    (actualOldHybridSignBank432 L cutF X Vstar regionOf (j.val+1) rX rVs query a)
    keep (actualOldCenteredFineSlotEquiv432 N L cutF) (actualOldCenteredFineSlotEquiv432 N L cutF)

def actualOldHybridRegionOlder432
    (L:ℕ)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (keep:∀i l,Finset ((actualOldHybridSignBank432 L cutF X Vstar regionOf (j.val+1)
      rX rVs query a).Path i l)):ActualOldResolvedPath432 (Slot N.val) (Slot N.val) Read:=
  actualOldResolvedColorChartPath432
    (actualOldHybridSignBank432 L cutF X Vstar regionOf (j.val+1) rX rVs query a)
    (actualOldHybridSignBank432 L cutF X Vstar regionOf j.val rX rVs query a)
    (fun _ _=>Equiv.refl _) keep
    (actualOldCenteredFineSlotEquiv432 N L cutF) (actualOldCenteredFineSlotEquiv432 N L cutF)

/-- The actual finite chosen region occurrence path list uses
the literal newest primitive path type. Same complete kept
labels are evaluated on both fields, with separate actual
read maps. This supplies the original region source family,
not a dense matrix stand-in or an independent repair. -/
def actualOldSelectedHybridRegion432
    (L:ℕ)(cutF:Paper.Lattice N)(X Vstar:Paper.GaugeField N)
    (regionOf:ActualMidStoredLink432 N→Option (Fin q))(j:Fin q)
    (rX rVs query:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (keep:∀i l,Finset ((actualOldHybridSignBank432 L cutF X Vstar regionOf (j.val+1)
      rX rVs query a).Path i l))
    (terms:List (List (ActualOldSameBareDuhamelPath432
      (actualOldHybridRegionNewest432 L cutF X Vstar regionOf j rX rVs query a keep).bank)))
    (guard:List Read):ActualOldSelectedDuhamelRegion432 (Slot N.val) Read:=
  let plus:=actualOldHybridRegionNewest432 L cutF X Vstar regionOf j rX rVs query a keep
  let minus:=actualOldHybridRegionOlder432 L cutF X Vstar regionOf j rX rVs query a keep
  ⟨plus.bank,minus.bank,plus.reads,minus.reads,fun _ _=>Equiv.refl _,terms,guard⟩

end
end Step17Source.Occupied.Marked
