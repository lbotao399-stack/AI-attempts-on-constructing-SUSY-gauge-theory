import Step05ActualPrimaryRareOrderedVariantReentry432
import Step05ActualFirstOriginalPhysicalPrRoster432
import ActualChronologicalPhysicalHeldChart432
import Mathlib.Tactic

/-! Literal first primary Pr fine/default/q/regular chart rare input
rosters on raw 2N physical links. Same selected regular coordinate
set and actual held law. Keep complete original tests even if q
suppressed. Fixed original face order supplied; no Finset.toList
as invented priority. Noise/remote E full lists separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (regular:Finset (Link (N*2).val))

/-- Actual raw positive plaquette stored links in their literal
matrix product order. Reverse two terms still read those SAME
positive links; no negative-link remapping to a different site. -/
def actualFirstPrFineStoredReadList432 (p:F):List (Link (N*2).val):=
  [(X.fx p,X.fμ p),(advance (X.fx p) (X.fμ p),X.fν p),
    (advance (X.fx p) (X.fν p),X.fμ p),(X.fx p,X.fν p)]

/-- Keep raw logical read order; filter only by actual selected
regular coordinate set. Tree/frozen data stay original structural
reads but are not fresh Gaussian representative events. -/
def actualFirstPrRegularReadList432 (es:List (Link (N*2).val)):
    List (Link (N*2).val):=es.filter fun e=>decide (e∈regular)

def actualFirstPrFineDefaultRareList432 (p:F):List (Link (N*2).val):=
  actualFirstPrRegularReadList432 N regular (actualFirstPrFineStoredReadList432 N M X p)

/-- Exact original ordered q incident-face query list. All labels
in actualOriginalQIncidentFaceRoster required even if q suppressed.
Caller supplies literal original order and no omitted face proof;
numerical reads retain repetitions across different faces. -/
def actualFirstPrQStoredReadList432 (orderedIncident:NativeSite (N*2).val→List F)
    (x:NativeSite (N*2).val):List (Link (N*2).val):=
  (orderedIncident x).flatMap (actualFirstPrFineStoredReadList432 N M X)

def actualFirstPrQRareList432 (orderedIncident:NativeSite (N*2).val→List F)
    (x:NativeSite (N*2).val):List (Link (N*2).val):=
  actualFirstPrRegularReadList432 N regular
    (actualFirstPrQStoredReadList432 N M X orderedIncident x)

theorem actualFirstPrFineDefaultRare_mem432 (p:F)(e:Link (N*2).val)
    (he:e∈actualFirstPrFineStoredReadList432 N M X p)(hr:e∈regular):
    e∈actualFirstPrFineDefaultRareList432 N M X regular p:=by
  simp [actualFirstPrFineDefaultRareList432,actualFirstPrRegularReadList432,he,hr]

theorem actualFirstPrQRare_mem432 (orderedIncident:NativeSite (N*2).val→List F)
    (x:NativeSite (N*2).val)
    (hComplete:(orderedIncident x).toFinset=actualOriginalQIncidentFaceRoster432 X x)
    (p:F)(hp:p∈actualOriginalQIncidentFaceRoster432 X x)
    (e:Link (N*2).val)(he:e∈actualFirstPrFineStoredReadList432 N M X p)(hr:e∈regular):
    e∈actualFirstPrQRareList432 N M X regular orderedIncident x:=by
  have hx:p∈orderedIncident x:=by
    rw [←List.mem_toFinset,hComplete]
    exact hp
  unfold actualFirstPrQRareList432 actualFirstPrRegularReadList432 actualFirstPrQStoredReadList432
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨p,hx,he⟩,by simpa using hr⟩

/-- Actual broad chart scalar uses the same one regular held
coordinate; all 3 Lie color entries refer to one event key. -/
def actualFirstPrChartRareList432
    (e:ActualFirstOriginalRegularLink432 N regular):List (Link (N*2).val):=[e.val]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstPrQRare_mem432
