import ActualOriginalE2StartupRawRoster
import OriginalActualCanonicalOpenWord851
import OriginalActualThreeListArgumentMatrices948

/-! Source-level bridge from the actual ORIGINAL old field
polynomial to the literal chronological raw first list. Use
original slotOrder (site, spin, color), NOT a doubled target
dictionary. Canonicalization takes place on the raw exterior
word before the mixed inherited/comparison continuation. A
repeated raw coordinate is zero in the true exterior algebra;
one signed sorting factor is retained. 4.32 source rebind of
the 4.19 old field-order input; no cross-version replay claimed.
-/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.ActualCanonicalOpenWord851 XuGap.ActualWickOrderedRecords851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

/-- Original physical lexicographic slot order already used
by the exact original Berezin integral. -/
abbrev OldRawIndex (n:ℕ):=Fin (slotCount n)

def actualOldRawCoordinateBasis (i:OldRawIndex n):Test (Slot n):=
  axis ((slotOrder n).symm i)

def actualOldRawCanonical (l:List (Slot n)):Option (ℂ×List (OldRawIndex n)):=
  actualCanonicalOpen (l.map (slotOrder n))

theorem actualOldRawListOpenProduct (l:List (Slot n)):
    letters (l.map axis)=
      openProduct actualOldRawCoordinateBasis (l.map (slotOrder n)):=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    rw [List.map_cons,letters_cons,List.map_cons,openProduct,←ih]
    simp [gen,actualOldRawCoordinateBasis]

/-- The actual physical raw word equals the canonical ordered
one, or zero on a repeated raw coordinate. No bound from a
fake key embedding on a collided raw word. -/
theorem actualOldRawCanonicalExact (l:List (Slot n)):
    letters (l.map axis)=evalOpen actualOldRawCoordinateBasis (actualOldRawCanonical l):=by
  rw [actualOldRawListOpenProduct]
  exact (actualCanonicalOpenExact _ _).symm

theorem actualOldRawCanonicalLength (l:List (Slot n))(a:ℂ)(w:List (OldRawIndex n))
    (h:actualOldRawCanonical l=some (a,w)):
    ‖a‖=1 ∧ w.length=l.length ∧ w.Pairwise (·<·):=by
  obtain ⟨ha,hp,hs⟩:=actualCanonicalOpenData (l.map (slotOrder n)) a w h
  exact ⟨ha,by simpa using hp.length_eq,hs⟩

/-- Full three-list slot roster for one true raw canonical
word and actual previously canonicalized inherited/comparison
words. Same physical slots are allowed across different lists;
their type summands are distinct and carry the exact ordered
continuation factors. -/
def actualOldThreeListWord (raw:List (OldRawIndex n))
    (old comparison:List (SignedSlot (Slot n))):List (ActualSlots (Slot n)):=
  (raw.map (fun i=>Sum.inl ((slotOrder n).symm i)))++
    (old.map (fun i=>Sum.inr (Sum.inl i)))++
      (comparison.map (fun i=>Sum.inr (Sum.inr i)))

theorem actualOldThreeListWordLength (raw:List (OldRawIndex n))
    (old comparison:List (SignedSlot (Slot n))):
    (actualOldThreeListWord raw old comparison).length=
      raw.length+old.length+comparison.length:=by
  simp [actualOldThreeListWord]

theorem actualOldThreeListWordNodup (raw:List (OldRawIndex n))
    (old comparison:List (SignedSlot (Slot n)))
    (hr:raw.Nodup)(ho:old.Nodup)(hc:comparison.Nodup):
    (actualOldThreeListWord raw old comparison).Nodup:=by
  simp [actualOldThreeListWord,List.nodup_append,
    List.nodup_map_iff_of_injective,Sum.inl_injective,Sum.inr_injective,
    (slotOrder n).symm.injective,Function.Injective.comp,hr,ho,hc,List.disjoint_left]

/-- True distinct complete chronological key used by the
existing physical path-assignment all-output estimate. -/
def actualOldThreeListKey (raw:List (OldRawIndex n))
    (old comparison:List (SignedSlot (Slot n)))
    (hr:raw.Nodup)(ho:old.Nodup)(hc:comparison.Nodup):
    Fin (actualOldThreeListWord raw old comparison).length ↪ ActualSlots (Slot n) where
  toFun:=(actualOldThreeListWord raw old comparison).get
  inj':=(actualOldThreeListWordNodup raw old comparison hr ho hc).get_injective

/-- The first raw input uses the exact original old E1/E2
normalized raw polynomial, including actual gauge replacement
scalar for the E2 force. The extraction of the extensive
startup constant is not performed separately on every word. -/
def actualOldFirstEquationRaw (which:Bool)(β h t:ℝ)
    (U:Config n)(x:Site n)(α:Fin 2):Bra (Slot n):=
  if which then actualOldE1NormalizedRawInput β h t U x α
  else actualOldE2NormalizedRawInput β h t U x α

theorem actualOldFirstEquationRawRead (which:Bool)(β h t:ℝ)
    (U:Config n)(x:Site n)(α:Fin 2)(W:Bra (Slot n)):
    (if which then originalE1Read β h t U x α W else originalE2Read β h t U x α W)=
      (startupScalar β:ℂ)^(6*n^4)*
        centeredField U (actualOldFirstEquationRaw which β h t U x α*W):=by
  cases which <;>
    simp [actualOldFirstEquationRaw,actualOldE1NormalizedRawInput_read,
      actualOldE2NormalizedRawInput_read]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldRawCanonicalExact
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldThreeListKey
