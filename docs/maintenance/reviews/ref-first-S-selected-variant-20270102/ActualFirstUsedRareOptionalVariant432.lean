import Step05ActualPrimaryRareOrderedVariantReentry432
import Step05ActualFirstOptionalSelectedKeyReentry432
import Step05ActualFirstPrPhysicalPlateauZero432
import ActualFirstPhysicalRareColorEmbedding432

/-! Same actual Used centered three-color coordinates and
original selected optional variant. Physical event image
deduplicates links only; ordered h occurrences remain.
No independent likelihood family. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualChosenSeedSector851
open scoped Classical BigOperators
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

/-- Exactly genuine physical moving Used links, all three
colors of selected actual location roster. This is not a
global injection of every link nor arbitrary new coordinate. -/
abbrev ActualFirstRareUsedLink432 :=
  {e:Link (N*2).val//∀c:Fin 3,∃i:A.used,A.w.loc i.val=(e,c)}

def actualFirstRareUsedColor432(e:ActualFirstRareUsedLink432 A)(c:Fin 3):A.used:=
  Classical.choose (e.property c)

theorem actualFirstRareUsedColorLoc432(e:ActualFirstRareUsedLink432 A)(c:Fin 3):
    A.w.loc (actualFirstRareUsedColor432 A e c).val=(e.val,c):=
  Classical.choose_spec (e.property c)

def actualFirstRareCenteredRadius432(z:A.used→ℝ)(e:ActualFirstRareUsedLink432 A):ℝ:=
  Real.sqrt (∑c:Fin 3,(z (actualFirstRareUsedColor432 A e c))^2)

/-- Centered noise Z, not physical a=mean+g Z. The quiet
support ends at 2R0, its plateau is R0. Original complete
physical guard is chosen strictly beyond this support. -/
def actualFirstRareQuiet432(χ:ℝ→ℝ)(R0:ℝ)(e:ActualFirstRareUsedLink432 A)(z:A.used→ℝ):ℂ:=
  smallProfile χ R0 (actualFirstRareCenteredRadius432 A z e)

theorem actualFirstRareQuietOne432(χ:ℝ→ℝ)(R0:ℝ)(e:ActualFirstRareUsedLink432 A)(z:A.used→ℝ)
    (hR:0<R0)(hχ:∀s,0≤s→s≤1→χ s=1)
    (hsmall:actualFirstRareCenteredRadius432 A z e≤R0):
    actualFirstRareQuiet432 A χ R0 e z=1:=by
  unfold actualFirstRareQuiet432
  exact_mod_cast actualFirstPrSmallProfileOne432 χ R0
    (actualFirstRareCenteredRadius432 A z e) hR (Real.sqrt_nonneg _) hsmall hχ

theorem actualFirstRareQuietNonzeroSmall432(χ:ℝ→ℝ)(R0:ℝ)(e:ActualFirstRareUsedLink432 A)(z:A.used→ℝ)
    (hR:0<R0)(hχ:∀s,4≤s→χ s=0)
    (hn:actualFirstRareQuiet432 A χ R0 e z≠0):
    actualFirstRareCenteredRadius432 A z e<2*R0:=by
  by_contra hh
  have hratio:2≤actualFirstRareCenteredRadius432 A z e/R0:=
    (le_div_iff₀ hR).2 (le_of_not_gt hh)
  have hsq:4≤(actualFirstRareCenteredRadius432 A z e/R0)^2:=by nlinarith
  apply hn
  unfold actualFirstRareQuiet432 smallProfile
  exact_mod_cast hχ _ hsq

variable {Key:Type*}[Fintype Key][DecidableEq Key]
variable (read:Key→List (ActualFirstRareUsedLink432 A))
variable (rare:Key→Bool)(h:Key→(A.used→ℝ)→ℂ)
variable (χ:ℝ→ℝ)(R0:ℝ)

/-- One original physical base alternative for each occupied
key; its rare positions (if genuinely required) refine same
chosen h, not a new factor. Original primary E absent. -/
abbrev ActualFirstOccupiedFullVariant432(k:Key):Type:=
  actualFirstOptionalFullVariant432 (Base:=fun _=>Unit) (fun k _=>read k) k

def actualFirstOccupiedFullVariantValue432(k:Key)
    (v:ActualFirstOccupiedFullVariant432 A read k)(z:A.used→ℝ):ℂ:=
  actualFirstOptionalFullVariantValue432 (fun k (_:Unit)=>read k)
    (fun k _=>rare k) (fun k _=>h k) (actualFirstRareQuiet432 A χ R0) k v z

/-- Actual complete same-chart strict small guard implication.
If all quiet factors are nonzero, every actual ordered
argument lies strictly within 2R0; empty list entails h=0
for a genuine rare role. This derives exact h*product=0
rather than just h=0 when all quiet factors equal one. -/
theorem actualFirstRareCompleteQuietZero432 (k:Key)(z:A.used→ℝ)
    (hR:0<R0)(hχ:∀s,4≤s→χ s=0)
    (hProtected:rare k=true→
      (∀e∈read k,actualFirstRareCenteredRadius432 A z e<2*R0)→h k z=0)
    (hr:rare k=true):
    h k z=0∨((read k).map (fun e=>actualFirstRareQuiet432 A χ R0 e z)).prod=0:=by
  by_cases hn:((read k).map (fun e=>actualFirstRareQuiet432 A χ R0 e z)).prod=0
  · exact Or.inr hn
  · apply Or.inl
    apply hProtected hr
    intro e he
    apply actualFirstRareQuietNonzeroSmall432 A χ R0 e z hR hχ
    intro hz
    apply hn
    exact List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨e,he,hz⟩)

variable (choice:∀k,Option (ActualFirstOccupiedFullVariant432 A read k))
local instance (k:Key):Fintype (ActualFirstOccupiedFullVariant432 A read k):=by
  unfold ActualFirstOccupiedFullVariant432 actualFirstOptionalFullVariant432
  infer_instance

/-- Actual selected key/variant image, not all possible
physical h alternatives. None never evaluates h or any quiet
predicate. Rare representative is a physical link. -/
def actualFirstOccupiedSelectedLabels432:
    Finset (Σk:Key,ActualFirstOccupiedFullVariant432 A read k):=
  actualPhysicalSelectedOptionalLabels432 choice

def actualFirstOccupiedSelectedRareRep432
    (p:Σk:Key,ActualFirstOccupiedFullVariant432 A read k):Option (ActualFirstRareUsedLink432 A):=
  actualFirstOptionalFullRareRepresentative432 (fun k (_:Unit)=>read k) p.1 p.2

def actualFirstOccupiedSelectedRareImage432:Finset (ActualFirstRareUsedLink432 A):=
  actualFirstSelectedRareEventImage432 (actualFirstOccupiedSelectedLabels432 A read choice)
    (actualFirstOccupiedSelectedRareRep432 A read)

/-- Inject only distinct actually selected rare physical
representative links into exact Used all-color coordinates. -/
def actualFirstOccupiedRareColorEmbedding432:
    (actualFirstOccupiedSelectedRareImage432 A read choice×Fin 3)↪A.used where
  toFun p:=actualFirstRareUsedColor432 A p.1.val p.2
  inj':=by
    intro a b hab
    have h:=congrArg (fun i:A.used=>A.w.loc i.val) hab
    simp only [actualFirstRareUsedColorLoc432] at h
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst h))) (congrArg Prod.snd h)

end Step17Source.Occupied.Marked
