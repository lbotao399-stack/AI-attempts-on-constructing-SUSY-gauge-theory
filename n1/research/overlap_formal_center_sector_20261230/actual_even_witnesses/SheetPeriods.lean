import QSeam

/-! A binary two-cochain on double-wrap plaquettes. The six periods are
measured in Z/2 on coordinate planes at arbitrary transverse positions. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Transport Actual1655.Spectral
open scoped Matrix
namespace Actual1655.EvenFlux

variable {N : Side}

def sheets {N : Side} (b : Axis → Axis → Bool) : Faces N :=
  fun x i j => if x i = -1 ∧ x j = -1 then b i j else false

/-- The sum modulo two on the six oriented boundary squares of a unit cube. -/
def CubeClosed (f : Faces N) : Prop :=
  ∀ (x : Site N) (i j k : Axis), i ≠ j → j ≠ k → k ≠ i →
    ((f x i j ^^ f (x + step k) i j) ^^ (f x j k ^^ f (x + step i) j k) ^^
      (f x k i ^^ f (x + step j) k i)) = false

def period (f : Faces N) (x : Site N) (i j : Axis) : ZMod 2 :=
  ∑ u : Per N, ∑ v : Per N,
    if f (Function.update (Function.update x i u) j v) i j then 1 else 0

/-- Lexicographic order on distinct increasing pairs of axes. -/
def periods (f : Faces N) (x : Site N) : Fin 6 → ZMod 2 :=
  ![period f x 0 1, period f x 0 2, period f x 0 3,
    period f x 1 2, period f x 1 3, period f x 2 3]

def sheetBits (b : Axis → Axis → Bool) : Fin 6 → ZMod 2 :=
  ![if b 0 1 then 1 else 0, if b 0 2 then 1 else 0, if b 0 3 then 1 else 0,
    if b 1 2 then 1 else 0, if b 1 3 then 1 else 0, if b 2 3 then 1 else 0]

theorem sheets_sym (N : Side) (b : Axis → Axis → Bool) (hs : ∀ i j, b i j = b j i) :
    SymmetricFaces (sheets (N:=N) b) := by
  intro x i j
  simp only [sheets, and_comm, hs]

theorem sheets_shift (b : Axis → Axis → Bool) (x : Site N) (i j k : Axis)
    (hi : i ≠ k) (hj : j ≠ k) :
    sheets b (x + step k) i j = sheets b x i j := by
  simp [sheets,hi,hj]

theorem sheets_closed (N : Side) (b : Axis → Axis → Bool) :
    CubeClosed (sheets (N:=N) b) := by
  intro x i j k hij hjk hki
  rw [sheets_shift b x i j k hki.symm hjk, sheets_shift b x j k i hij.symm hki,
    sheets_shift b x k i j hjk.symm hij]
  simp

theorem sheets_period (b : Axis → Axis → Bool) (x : Site N) (i j : Axis) (hij : i ≠ j) :
    period (sheets b) x i j = if b i j then 1 else 0 := by
  unfold period
  rw [Fintype.sum_eq_single (-1 : Per N)]
  · rw [Fintype.sum_eq_single (-1 : Per N)]
    · simp [sheets, Function.update_of_ne hij]
    · intro v hv
      simp [sheets, hv]
  · intro u hu
    simp [sheets, Function.update_of_ne hij, hu]

theorem sheets_periods (b : Axis → Axis → Bool) (x : Site N) :
    periods (sheets b) x = sheetBits b := by
  rw [periods, sheetBits, sheets_period b x 0 1 (by decide),
    sheets_period b x 0 2 (by decide), sheets_period b x 0 3 (by decide),
    sheets_period b x 1 2 (by decide), sheets_period b x 1 3 (by decide),
    sheets_period b x 2 3 (by decide)]

theorem faces_closed (N : Side) (A B : Axis → Bool) : CubeClosed (faces (N:=N) A B) :=
  sheets_closed N (fun i j => (A i && B j) ^^ (B i && A j))

theorem faces_period (A B : Axis → Bool) (x : Site N) (i j : Axis) (hij : i ≠ j) :
    period (faces A B) x i j = if (A i && B j) ^^ (B i && A j) then 1 else 0 :=
  sheets_period (fun i j => (A i && B j) ^^ (B i && A j)) x i j hij

theorem faces_periods (A B : Axis → Bool) (x : Site N) :
    periods (faces A B) x = sheetBits (fun i j => (A i && B j) ^^ (B i && A j)) :=
  sheets_periods (fun i j => (A i && B j) ^^ (B i && A j)) x

#print axioms sheets_sym
#print axioms sheets_shift
#print axioms sheets_closed
#print axioms sheets_period
#print axioms sheets_periods
#print axioms faces_closed
#print axioms faces_period
#print axioms faces_periods
end Actual1655.EvenFlux
