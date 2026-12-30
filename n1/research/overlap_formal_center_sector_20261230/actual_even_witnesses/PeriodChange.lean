import SheetPeriods
import ChangeFaces

/-! Invariance of every coordinate period under changing link lifts.
Translation by a unit step permutes the summation variable on a slice.
Each parallel pair of boundary terms therefore cancels modulo two. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Transport Actual1655.Spectral
namespace Actual1655.EvenFlux
variable {N : Side}

def bitZ (a : Bool) : ZMod 2 := if a then 1 else 0

theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

theorem bitZ_injective : Function.Injective bitZ := by
  intro a b
  cases a <;> cases b <;> decide

def slicePoint (x : Site N) (i j : Axis) (u v : Per N) : Site N :=
  Function.update (Function.update x i u) j v

def sliceSum (x : Site N) (i j : Axis) (g : Site N → Bool) : ZMod 2 :=
  ∑ u : Per N, ∑ v : Per N, bitZ (g (slicePoint x i j u v))

theorem slice_xor (x : Site N) (i j : Axis) (g h : Site N → Bool) :
    sliceSum x i j (fun y => g y ^^ h y) = sliceSum x i j g + sliceSum x i j h := by
  simp only [sliceSum, bitZ_xor, Finset.sum_add_distrib]

theorem slice_first (x : Site N) (i j : Axis) (hij : i ≠ j) (g : Site N → Bool) :
    sliceSum x i j (fun y => g (y + step i)) = sliceSum x i j g := by
  have move (u v : Per N) : slicePoint x i j u v + step i = slicePoint x i j (u+1) v := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [slicePoint, Function.update_of_ne hij]
    by_cases hj : k = j
    · subst k
      simp [slicePoint,hi]
    simp [slicePoint, Function.update_of_ne hj,hi]
  unfold sliceSum
  simp only [move]
  exact Equiv.sum_comp (Equiv.addRight (1 : Per N))
    (fun u => ∑ v : Per N, bitZ (g (slicePoint x i j u v)))

theorem slice_second (x : Site N) (i j : Axis) (g : Site N → Bool) :
    sliceSum x i j (fun y => g (y + step j)) = sliceSum x i j g := by
  have move (u v : Per N) : slicePoint x i j u v + step j = slicePoint x i j u (v+1) := by
    funext k
    by_cases hj : k = j
    · subst k
      simp [slicePoint]
    simp [slicePoint, hj]
  unfold sliceSum
  simp only [move]
  exact Finset.sum_congr rfl fun u _ =>
    Equiv.sum_comp (Equiv.addRight (1 : Per N)) (fun v => bitZ (g (slicePoint x i j u v)))

theorem period_coboundary (z : Signs N) (x : Site N) (i j : Axis) :
    period (coboundary z) x i j = 0 := by
  by_cases hij : i = j
  · subst j
    simp [period, coboundary]
  let g (y : Site N) := z (y,i)
  let h (y : Site N) := z (y,j)
  change sliceSum x i j (fun y =>
    (g y ^^ h (y + step i)) ^^ (h y ^^ g (y + step j))) = 0
  rw [slice_xor, slice_xor, slice_xor, slice_first x i j hij h, slice_second x i j g]
  have cancel (a : ZMod 2) : a + a = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [add_comm (sliceSum x i j h) (sliceSum x i j g), cancel]

theorem period_change (b : Faces N) (z : Signs N) (x : Site N) (i j : Axis) :
    period (changeFaces b z) x i j = period b x i j := by
  have h := slice_xor x i j (fun y => b y i j) (fun y => coboundary z y i j)
  change period (changeFaces b z) x i j = period b x i j + period (coboundary z) x i j at h
  rwa [period_coboundary, add_zero] at h

theorem periods_change (b : Faces N) (z : Signs N) (x : Site N) :
    periods (changeFaces b z) x = periods b x := by
  simp only [periods, period_change]

theorem sheetBits_injective (b c : Axis → Axis → Bool)
    (hb : ∀ i j, b i j = b j i) (hc : ∀ i j, c i j = c j i)
    (db : ∀ i, b i i = false) (dc : ∀ i, c i i = false)
    (eq : sheetBits b = sheetBits c) : b = c := by
  have e01 : b 0 1 = c 0 1 := bitZ_injective (congrFun eq 0)
  have e02 : b 0 2 = c 0 2 := bitZ_injective (congrFun eq 1)
  have e03 : b 0 3 = c 0 3 := bitZ_injective (congrFun eq 2)
  have e12 : b 1 2 = c 1 2 := bitZ_injective (congrFun eq 3)
  have e13 : b 1 3 = c 1 3 := bitZ_injective (congrFun eq 4)
  have e23 : b 2 3 = c 2 3 := bitZ_injective (congrFun eq 5)
  funext i j
  fin_cases i <;> fin_cases j <;>
    first | rw [db,dc] | assumption | (rw [hb,hc]; assumption)

theorem sheets_unique (b c : Axis → Axis → Bool)
    (hb : ∀ i j, b i j = b j i) (hc : ∀ i j, c i j = c j i)
    (db : ∀ i, b i i = false) (dc : ∀ i, c i i = false)
    (z : Signs N) (eq : changeFaces (sheets b) z = sheets c) : b = c := by
  apply sheetBits_injective b c hb hc db dc
  have h := periods_change (sheets b) z (0 : Site N)
  rw [eq,sheets_periods,sheets_periods] at h
  exact h.symm

#print axioms bitZ_xor
#print axioms bitZ_injective
#print axioms slice_xor
#print axioms slice_first
#print axioms slice_second
#print axioms period_coboundary
#print axioms period_change
#print axioms periods_change
#print axioms sheetBits_injective
#print axioms sheets_unique
end Actual1655.EvenFlux
