import XuGap.Sprint01ChargeSelection
import XuGap.Sprint01UniformWard

/-!
# Charge-resolved E1, E2 and the common vacuum

The probe is part of every word. For a minus probe the active target
has charge -1 modulo four, the opposite source +1 modulo four.
-/
noncomputable section
namespace XuGap.Sprint01
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

def sourceKet (m : Bool) : Ket r.slots :=
  if m then uniformMark r.geometry.n (original U) else original U

def slotRead (m : Bool) (l : List r.slots) : ℂ :=
  fockForm (reference r.geometry.n) (word l (sourceKet r U m))

def selected (m : Bool) (l : List r.slots) : ℂ :=
  if (4 : ℤ) ∣ degree l then
    if m then 0 else slotRead r U m l
  else if m then slotRead r U m l else 0

def components (u : List r.slots → ℂ) (A B : r.slots → r.slots → ℂ)
    (w i : r.slots) (E q : ℂ) : Rows where
  F := E * u [w,i]
  Q := q * contract A (fun j k => u [w,i,j,k])
  R := q * singleRow B (fun a b => u [a,b]) w i
  S := 2*q * dotRow B w (fun k => u [i,k])
  D := 2*q * dotRow B w ((measured r.geometry.even).N i) * u []

variable (ha : gaugeDensity r.beta U ≠ 0) (hν : (4 : ℤ) ∣ indexValue r U)
include ha hν

theorem exactMask (m : Bool) : selected r U m = slotRead r U m := by
  funext l
  unfold selected
  by_cases h : (4 : ℤ) ∣ degree l
  · rw [if_pos h]
    cases m
    · rfl
    · exact (markedVanish r U ha hν l h).symm
  · rw [if_neg h]
    cases m
    · exact (unmarkedVanish r U ha hν l h).symm
    · rfl

theorem projectedPack (m : Bool) (A B : r.slots → r.slots → ℂ)
    (w i : r.slots) (E q : ℂ) :
    components r (selected r U m) A B w i E q =
    pack (measured r.geometry.even) (sourceKet r U m) A B w i E q := by
  rw [exactMask r U ha hν]
  rfl

theorem markedE1 (f w : Test r.slots) :
    let L := fockForm (reference r.geometry.n)
    let X := slotX r.geometry.n
    let B := f ᵥ* ((1-overlap U)*charge) ⬝ᵥ w
    2 * L (X w (X (f ᵥ* overlap U) (sourceKet r U true))) =
      -2 * L (X w (X f (original U))) + 2 * B * L (original U) := by
  dsimp only
  rw [show sourceKet r U true = uniformMark r.geometry.n (original U) from rfl]
  rw [markedFirstRow r.geometry.even ha, vacuumMark r U ha hν]
  ring

theorem markedDouble (A B : r.slots → r.slots → ℂ) (w i : r.slots) (E q : ℂ) :
    (pack (measured r.geometry.even) (sourceKet r U true) A B w i E q).D = 0 := by
  rw [← projectedPack r U ha hν]
  simp [components, selected, degree]

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.sourceKet
#print axioms XuGap.Sprint01.slotRead
#print axioms XuGap.Sprint01.selected
#print axioms XuGap.Sprint01.components
#print axioms XuGap.Sprint01.exactMask
#print axioms XuGap.Sprint01.projectedPack
#print axioms XuGap.Sprint01.markedE1
#print axioms XuGap.Sprint01.markedDouble
