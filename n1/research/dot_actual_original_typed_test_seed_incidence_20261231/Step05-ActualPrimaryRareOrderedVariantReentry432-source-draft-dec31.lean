import Step05ActualFirstOptionalAllFamilyPhysicalKeys432
import ActualSelectedRareScoreReceiver432
import Mathlib.Tactic

/-! Original primary §11.1(5) order of one h's complete Gaussian
argument list. Rare representative variants refine ONE selected h
key, position labels are distinct even if physical coordinates
repeat; actual event image deduplicates only representative sites.
No new Gaussian or independent h factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {I Z:Type*}

/-- The original ordered prefix expansion positions, with repeated
physical arguments retained. -/
def actualPrimaryRareOrderedWeights432 (χ:I→Z→ℂ)(z:Z):List I→List ℂ
  | []=>[]
  | i::is=>(1-χ i z)::(actualPrimaryRareOrderedWeights432 χ z is).map
      (fun x=>χ i z*x)

theorem actualPrimaryListMulSum432 (a:ℂ)(xs:List ℂ):
    (xs.map (fun x=>a*x)).sum=a*xs.sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,mul_add]

theorem actualPrimaryRareOrderedWeights_sum432 (χ:I→Z→ℂ)(z:Z)(is:List I):
    (actualPrimaryRareOrderedWeights432 χ z is).sum=
      1-(is.map (fun i=>χ i z)).prod:=by
  induction is with
  | nil=>simp [actualPrimaryRareOrderedWeights432]
  | cons i is ih=>
    simp only [actualPrimaryRareOrderedWeights432,List.sum_cons,List.map_cons,List.prod_cons]
    rw [actualPrimaryListMulSum432,ih]
    ring

/-- Actual h multiplication by its ordered rare expansion. The
plateau product identity is an actual source fact about h, not
inferred from one endpoint. -/
theorem actualPrimaryRareScalarReentry432 (h:Z→ℂ)(χ:I→Z→ℂ)
    (z:Z)(is:List I)
    (hzero:h z=0 ∨ (is.map (fun i=>χ i z)).prod=0):
    ((actualPrimaryRareOrderedWeights432 χ z is).map (fun w=>h z*w)).sum=h z:=by
  rw [actualPrimaryListMulSum432,actualPrimaryRareOrderedWeights_sum432]
  rcases hzero with h0|h0 <;> simp [h0]

/-- One actual selected rare representative variant: original complete
position i and the prefix preceding it, no new profile evaluation
on absent variants. This uses the original physical coordinate key
for each position, including repeats in the numerical label. -/
def actualPrimaryRareAt432 (χ:I→Z→ℂ)(z:Z)(is:List I)
    (i:Fin is.length):ℂ:=
  (1-χ (is.get i) z)*((is.take i.val).map (fun k=>χ k z)).prod

theorem actualPrimaryRareOrderedWeights_length432
    (χ:I→Z→ℂ)(z:Z)(is:List I):
    (actualPrimaryRareOrderedWeights432 χ z is).length=is.length:=by
  induction is with
  | nil=>rfl
  | cons i is ih=>simp [actualPrimaryRareOrderedWeights432,ih]

/-- Position-indexed physical rare variant is precisely the original
ordered prefix term. -/
theorem actualPrimaryRareAt_eq_get432 (χ:I→Z→ℂ)(z:Z)(is:List I)
    (i:Fin is.length):
    actualPrimaryRareAt432 χ z is i=
      (actualPrimaryRareOrderedWeights432 χ z is).get
        ⟨i.val,by rw [actualPrimaryRareOrderedWeights_length432];exact i.isLt⟩:=by
  induction is with
  | nil=>exact Fin.elim0 i
  | cons x xs ih=>
    cases i using Fin.cases with
    | zero=>simp [actualPrimaryRareAt432,actualPrimaryRareOrderedWeights432]
    | succ j=>
      simp [actualPrimaryRareAt432,actualPrimaryRareOrderedWeights432,List.take_succ_cons]
      have h:=ih j
      unfold actualPrimaryRareAt432 at h
      rw [←h]
      ring

theorem actualPrimaryRareAt_zero_of_plateau432
    (χ:I→Z→ℂ)(z:Z)(is:List I)(i:Fin is.length)
    (h:χ (is.get i) z=1):actualPrimaryRareAt432 χ z is i=0:=by
  simp [actualPrimaryRareAt432,h]

/-- Only the actual vanishing h branches are refined by an actual
rare position. Other original h use none; their long/seed status
is not a new rare event. The same actual complete read list and
fixed order are supplied by the physical selected source. -/
def actualPrimaryRareRefinedScalar432
    (requiresRare:Bool)(h:Z→ℂ)(χ:I→Z→ℂ)(z:Z)(is:List I):
    Option (Fin is.length)→ℂ
  | none=>if requiresRare then 0 else h z
  | some i=>if requiresRare then h z*actualPrimaryRareAt432 χ z is i else 0

/-- Exact all-variant re-entry, summing over the original positions
and the one absent-rare alternative. No factor for a separate
short Taylor grade or a second independent selected h. -/
theorem actualPrimaryRareRefinedScalarSum432
    (requiresRare:Bool)(h:Z→ℂ)(χ:I→Z→ℂ)(z:Z)(is:List I)
    (hzero:requiresRare=true→h z=0 ∨ (is.map (fun i=>χ i z)).prod=0):
    actualPrimaryRareRefinedScalar432 requiresRare h χ z is none+
      (∑i:Fin is.length,actualPrimaryRareRefinedScalar432 requiresRare h χ z is (some i))=h z:=by
  cases requiresRare with
  | false=>simp [actualPrimaryRareRefinedScalar432]
  | true=>
    simp only [actualPrimaryRareRefinedScalar432,if_true,zero_add]
    rw [←Finset.mul_sum]
    have hs:(∑i:Fin is.length,actualPrimaryRareAt432 χ z is i)=
      (actualPrimaryRareOrderedWeights432 χ z is).sum:=by
      rw [←List.sum_ofFn]
      congr 1
      apply List.ext_get <;> simp [actualPrimaryRareAt_eq_get432,
        actualPrimaryRareOrderedWeights_length432]
    rw [hs,actualPrimaryRareOrderedWeights_sum432]
    rcases hzero rfl with h0|h0 <;> simp [h0]

/-- The selected event's physical representative is the actual
argument at that position. Repeated positions with equal value
give one event in existing actualRareEvent image, not extra tails. -/
def actualPrimaryRarePhysicalRepresentative432 (is:List I)
    (i:Fin is.length):I:=is.get i

section CompleteKey
variable {Key:Type*}{Base:Key→Type*}

/-- Same actual physical key's base alternative then its original
rare representative position (if source requires). This remains
one exclusive variant type, not a new physical key. -/
def actualFirstOptionalFullVariant432
    (readList:∀k,Base k→List I)(k:Key):Type _ :=
  Σ v:Base k,Option (Fin (readList k v).length)

def actualFirstOptionalFullVariantValue432
    (readList:∀k,Base k→List I)(requiresRare:∀k,Base k→Bool)
    (h:∀k,Base k→Z→ℂ)(χ:I→Z→ℂ)(k:Key)
    (v:actualFirstOptionalFullVariant432 readList k)(z:Z):ℂ:=
  actualPrimaryRareRefinedScalar432 (requiresRare k v.1) (h k v.1)
    χ z (readList k v.1) v.2

def actualFirstOptionalFullRareRepresentative432
    (readList:∀k,Base k→List I)(k:Key)
    (v:actualFirstOptionalFullVariant432 readList k):Option I:=
  v.2.map (actualPrimaryRarePhysicalRepresentative432 (readList k v.1))

/-- Selected set's actual rare subset and event image; no tail
counted for none, and repeated physical event representatives map
to one actual coordinate event while all scalar occurrences remain. -/
def actualFirstSelectedRareOnly432 {O:Type*}[DecidableEq O]
    (selected:Finset O)(representative:O→Option I):Finset O:=
  selected.filter fun o=>(representative o).isSome

def actualFirstSelectedRareEventImage432 {O:Type*}[DecidableEq O][DecidableEq I]
    (selected:Finset O)(representative:O→Option I):Finset I:=by
  classical
  exact (actualFirstSelectedRareOnly432 selected representative).attach.image
    fun o=>(representative o.1).get (by
      have hm:=o.2
      unfold actualFirstSelectedRareOnly432 at hm
      exact (Finset.mem_filter.mp hm).2)

end CompleteKey

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPrimaryRareOrderedWeights_sum432
#print axioms Step17Source.Occupied.Marked.actualPrimaryRareScalarReentry432
