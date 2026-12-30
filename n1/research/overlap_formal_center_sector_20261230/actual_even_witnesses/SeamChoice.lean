import EvenAnchor
import SheetPeriods

/-! Turn an external six-bit period array into the two seam rows.
Order of periods is 01,02,03,12,13,23 in zero-based axes. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

abbrev Label := Bool × Bool × Bool × Bool × Bool × Bool

def form (l : Label) : Axis → Axis → Bool :=
  let (a,b,c,d,e,f) := l
  ![![false,a,b,c],![a,false,d,e],![b,d,false,f],![c,e,f,false]]

def fluxParity (l : Label) : Bool :=
  let (a,b,c,d,e,f) := l
  (a && f) ^^ (b && e) ^^ (c && d)

/-- The three triangles through axis 0 test for a cut. -/
def cut (l : Label) : Bool :=
  let (a,b,c,d,e,f) := l
  ((a ^^ b) == d) && ((a ^^ c) == e) && ((b ^^ c) == f)

def regular (l : Label) : Bool := !fluxParity l && !cut l

def exceptional (l : Label) : Bool :=
  !fluxParity l && cut l && l != (false,false,false,false,false,false)

/-- Choose a nonzero entry of the alternating form and read its two rows. -/
def pivot (l : Label) : Axis × Axis :=
  let (a,b,c,d,e,_) := l
  if a then (0,1) else if b then (0,2) else if c then (0,3)
  else if d then (1,2) else if e then (1,3) else (2,3)

def first (l : Label) := form l (pivot l).1
def second (l : Label) := form l (pivot l).2

theorem form_sym (l : Label) (i j : Axis) : form l i j = form l j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem form_diag (l : Label) (i : Axis) : form l i i = false := by
  fin_cases i <;> rfl

theorem bits_injective : Function.Injective (fun l => sheetBits (form l)) := by
  intro l m h
  have e : ∀ a b : Bool, (if a then (1:ZMod 2) else 0) = (if b then 1 else 0) → a = b := by
    decide
  exact Prod.ext (e _ _ (congrFun h 0)) (Prod.ext (e _ _ (congrFun h 1))
    (Prod.ext (e _ _ (congrFun h 2)) (Prod.ext (e _ _ (congrFun h 3))
    (Prod.ext (e _ _ (congrFun h 4)) (e _ _ (congrFun h 5))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem label_count :
    (Finset.univ.filter (fun l => regular l = true)).card = 28 ∧
    (Finset.univ.filter (fun l => exceptional l = true)).card = 7 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem reconstruct (l : Label) (even : fluxParity l = false) (i j : Axis) :
    form l i j = ((first l i && second l j) ^^ (second l i && first l j)) := by
  suffices h : ∀ a b c d e f : Bool, let t : Label := (a,b,c,d,e,f)
      fluxParity t = false → ∀ u v : Axis,
        form t u v = ((first t u && second t v) ^^ (second t u && first t v)) by
    exact h l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 even i j
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem clear_seams (l : Label) (hl : regular l = true) :
    ∀ c, ∃ i, effective (first l) (second l) c i = true := by
  suffices h : ∀ a b c d e f : Bool, let t : Label := (a,b,c,d,e,f)
      regular t = true → ∀ r : Sheet, ∃ i, effective (first t) (second t) r i = true by
    exact h l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 hl
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem resonant_seams (l : Label) (hl : exceptional l = true) :
    ∃ c, (∀ i, effective (first l) (second l) c i = false) ∧
      ∀ d, d ≠ c → ∃ i, effective (first l) (second l) d i = true := by
  suffices h : ∀ a b c d e f : Bool, let t : Label := (a,b,c,d,e,f)
      exceptional t = true → ∃ r : Sheet, (∀ i, effective (first t) (second t) r i = false) ∧
        ∀ u, u ≠ r → ∃ i, effective (first t) (second t) u i = true by
    exact h l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 hl
  decide +kernel

theorem reconstruct_faces (N : Side) (l : Label) (h : fluxParity l = false) :
    sheets (N:=N) (form l) = faces (first l) (second l) := by
  funext x i j
  rw [sheets,faces,reconstruct l h]

#print axioms form_sym
#print axioms form_diag
#print axioms bits_injective
#print axioms label_count
#print axioms reconstruct
#print axioms clear_seams
#print axioms resonant_seams
#print axioms reconstruct_faces
end Actual1655.EvenFlux
