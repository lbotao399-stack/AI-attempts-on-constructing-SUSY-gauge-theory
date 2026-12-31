import ActualChronologicalPhysicalComponentActivity432
import ActualLemma11OptionalVariantExpansion432

/-! Literal bounded occupied series roster.  The inputs are the physical
nondefault face/noise choices, ORIGINAL disjoint incoming K supports,
one exclusive option per optional key, and actual exponential
multiplicities. Required B is derived from the actual seed graph,
not another independently chosen subset. No dropped default is tested
again when enumerating the selected optional terms. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualChosenSeedSector851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSeedOwnerCardinality851 XuGap.NativeSchwartz
open scoped BigOperators
variable {F B K Opt E:Type*}
  [Fintype F][DecidableEq F][Fintype B][DecidableEq B]
  [Fintype K][DecidableEq K][Fintype Opt][DecidableEq Opt]
  [Fintype E][DecidableEq E]
variable {V:Opt→Type*}[∀k,Fintype (V k)]
variable [∀k,DecidableEq (V k)]
variable (N M:ℕ+)(cut:ℕ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

/-- Each coordinate of mult is independently bounded; the count is NOT
a count of output targets, label permutations, or logarithm tuples. -/
abbrev ActualOccupiedCutoffChoices :=
  Finset F × Finset B × Finset K × (∀k:Opt,Option (V k)) × (E→Fin (cut+1))

variable (choice:ActualOccupiedCutoffChoices (F:=F)(B:=B)(K:=K)(E:=E)(V:=V) cut)
abbrev chosenFine := choice.1
abbrev chosenNoise := choice.2.1
abbrev chosenK := choice.2.2.1
abbrev chosenOptional := choice.2.2.2.1

def chosenExponentMult (e:E):ℕ:=(choice.2.2.2.2 e).val

def actualChosenVariantKeys:Finset (Σ k:Opt,V k):=by
  classical
  exact Finset.univ.filter (fun kv=>chosenOptional cut choice kv.1=some kv.2)

theorem actualChosenVariant_unique (k:Opt)(v w:V k)
    (hv:Sigma.mk k v∈actualChosenVariantKeys cut choice)
    (hw:Sigma.mk k w∈actualChosenVariantKeys cut choice):v=w:=by
  have ev:chosenOptional cut choice k=some v:=(Finset.mem_filter.mp hv).2
  have ew:chosenOptional cut choice k=some w:=(Finset.mem_filter.mp hw).2
  exact Option.some.inj (ev.symm.trans ew)

variable (Bad:Finset (NativeSite M.val))
variable (rawSites:ActualRawSeed F B M.val→Finset (NativeSite M.val))(r:ℝ)

abbrev ActualCutoffOwner:=ActualRawOwner M.val (chosenFine cut choice)
  (chosenNoise cut choice) Bad rawSites r

/-- Project stable raw member sets of all actual mandatory owners.
Neither the class representative nor its numeric value is a label. -/
def actualCutoffRequiredB:Finset (Finset (ActualRawSeed F B M.val)):=by
  classical
  exact Finset.univ.image (fun s:ActualSelectedRawSeed M.val
    (chosenFine cut choice) (chosenNoise cut choice) Bad=>
    actualRawOwnerID M.val (chosenFine cut choice) (chosenNoise cut choice) Bad rawSites r
      (originalFullSeedOwner851
        (actualRawSelectedSites M.val (chosenFine cut choice) (chosenNoise cut choice) Bad rawSites) r s))

theorem actualCutoffRequiredB_mem (A:Finset (ActualRawSeed F B M.val)):
    A∈actualCutoffRequiredB M cut choice Bad rawSites r↔
      ∃s:ActualSelectedRawSeed M.val (chosenFine cut choice) (chosenNoise cut choice) Bad,
        actualRawOwnerID M.val (chosenFine cut choice) (chosenNoise cut choice) Bad rawSites r
          (originalFullSeedOwner851
            (actualRawSelectedSites M.val (chosenFine cut choice) (chosenNoise cut choice) Bad rawSites) r s)=A:=by
  classical
  simp [actualCutoffRequiredB]

def actualCutoffPhysicalBank :=
  actualOccupiedSelectedBank (chosenExponentMult cut choice)
    (actualCutoffRequiredB M cut choice Bad rawSites r) (chosenK cut choice)
    (actualChosenVariantKeys cut choice)

/-- Actual original K disjointness, flagged incidence before projection,
and eligibility of selected q only. The predicate is checked once on
the full selected sector; no optional absent q reads any chart. -/
def actualCutoffCompatible
    (original:K→Finset (FSite N))(recorded:K→Finset (FSite N))
    (fineBad:Finset (FSite N))(incident:F→Finset (FSite N))
    (qsite:∀k:Opt,V k→Option (FSite N)):Prop:=
  (∀a∈chosenK cut choice,∀b∈chosenK cut choice,a≠b→Disjoint (original a) (original b)) ∧
  (∀a∈chosenK cut choice,recorded a=fineBad∩original a) ∧
  (∀a∈chosenK cut choice,∀x∈recorded a,∃p∈chosenFine cut choice,x∈incident p) ∧
  (∀kv∈actualChosenVariantKeys cut choice,∀x,qsite kv.1 kv.2=some x→
    ∀a∈chosenK cut choice,x∉original a)

/-- All finite physical choices satisfying the original structural
compatibility; profiles may still vanish. No constraint on the sign or
nonzero value of the expanded product itself. -/
def actualCutoffFeasibleChoices
    (original:K→Finset (FSite N))(recorded:K→Finset (FSite N))
    (fineBad:Finset (FSite N))(incident:F→Finset (FSite N))
    (qsite:∀k:Opt,V k→Option (FSite N)):
    Finset (ActualOccupiedCutoffChoices (F:=F)(B:=B)(K:=K)(E:=E)(V:=V) cut):=by
  classical
  exact Finset.univ.filter (fun c=>actualCutoffCompatible N cut c original recorded fineBad incident qsite)

/-- The physical mandatory family and selected optional variant bank
are deterministic functions of this choice, including all numbered E
copies. Enlarged support and each selected preexisting branch then
enter the actual graph, rather than producing independent labels. -/
theorem actualCutoffPhysicalBank_seed :
    (actualCutoffPhysicalBank M cut choice Bad rawSites r).mandatorySeed=
      actualCutoffRequiredB M cut choice Bad rawSites r:=rfl

theorem actualCutoffPhysicalBank_incoming :
    (actualCutoffPhysicalBank M cut choice Bad rawSites r).incomingK=chosenK cut choice:=rfl

theorem actualCutoffExponentBound(e:E):chosenExponentMult cut choice e≤cut:=by
  have h:chosenExponentMult cut choice e<cut+1:=(choice.2.2.2.2 e).isLt
  omega

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualChosenVariant_unique
#print axioms Step17Source.Occupied.HardTwo.actualCutoffRequiredB_mem
#print axioms Step17Source.Occupied.HardTwo.actualCutoffExponentBound
