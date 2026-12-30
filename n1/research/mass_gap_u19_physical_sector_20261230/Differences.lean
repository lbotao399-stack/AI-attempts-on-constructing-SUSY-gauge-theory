import LatticeGap.Checks.NotZero

/-! Finite translation differences. The slots stay in their original order. -/

noncomputable section
open MeasureTheory Filter GoT LatticeGap
open scoped Topology
namespace PhysicalSector

/-- One independent spatial shift per singleton or unordered two-block split. -/
def shifts (x : Fin 7 → E4) : List (Fin 4 → E4) :=
  [![x 0,0,0,0], ![0,x 1,0,0], ![0,0,x 2,0], ![0,0,0,x 3],
   ![x 4,x 4,0,0], ![x 5,0,x 5,0], ![x 6,0,0,x 6]]

def differences : List (Fin 4 → E4) → ((Fin 4 → E4) → ℂ) → (Fin 4 → E4) → ℂ
  | [], g, y => g y
  | a :: l, g, y => differences l g y - differences l g (y + a)

variable {a : Fin 4 → E4} {g : (Fin 4 → E4) → ℂ}

theorem differences_add (l : List (Fin 4 → E4)) (g h : (Fin 4 → E4) → ℂ) (y : Fin 4 → E4) :
    differences l (fun t => g t + h t) y = differences l g y + differences l h y := by
  induction l generalizing y with
  | nil => rfl
  | cons _ _ ih => simp only [differences, ih]; ring

theorem differences_shift (l : List (Fin 4 → E4)) (h : ∀ t, g (t + a) = g t) (y : Fin 4 → E4) :
    differences l g (y + a) = differences l g y := by
  induction l generalizing y with
  | nil => exact h _
  | cons b _ ih =>
    simp only [differences, ih, add_right_comm y a b]

theorem differences_zero {l : List (Fin 4 → E4)} (ha : a ∈ l) (h : ∀ t, g (t + a) = g t)
    (y : Fin 4 → E4) : differences l g y = 0 := by
  induction l generalizing y with
  | nil => simp at ha
  | cons b l ih =>
    rw [differences]
    rcases List.mem_cons.mp ha with rfl | hb
    · exact sub_eq_zero.mpr (differences_shift l h y).symm
    · rw [ih hb, ih hb, sub_self]

/-- Time labels are unchanged on all the translated lists. -/
def spatial (a : Fin 4 → E4) : Prop := ∀ j, a j 0 = 0

theorem spatial_add {a b : Fin 4 → E4} (ha : spatial a) (hb : spatial b) : spatial (a + b) :=
  fun j => by simp [ha j, hb j]

theorem shifts_spatial {x : Fin 7 → E4} (hx : ∀ i, x i 0 = 0) :
    ∀ a ∈ shifts x, spatial a := by
  intro a ha
  simp only [shifts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro j <;> fin_cases j <;>
    first | rfl | exact hx 0 | exact hx 1 | exact hx 2 | exact hx 3 | exact hx 4 | exact hx 5 | exact hx 6

def moved (f : Fin 4 → Test) (a : Fin 4 → E4) : Fin 4 → Test :=
  fun j => LatticeGap.Zero.mv (a j) (f j)

theorem moved_support {f : Test} {x y : E4} (h : x ∈ tsupport (LatticeGap.Zero.mv y f)) :
    x - y ∈ tsupport f := by
  have sub : tsupport (LatticeGap.Zero.mv y f) ⊆ (fun z => z - y) ⁻¹' tsupport f :=
    closure_minimal (fun z hz => subset_tsupport f hz)
      ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))
  exact sub h

theorem moved_ordered {f : Fin 4 → Test} (hf : TimeOrdered f) (ha : spatial a) :
    TimeOrdered (moved f a) := by
  refine ⟨fun j => LatticeGap.Zero.mv_supp _ (hf.1 j), ?_⟩
  intro i j hij x hx y hy
  have e := hf.2 i j hij (x - a i) (moved_support hx) (y - a j) (moved_support hy)
  simpa only [PiLp.sub_apply, ha i, ha j, sub_zero] using e

#print axioms PhysicalSector.shifts
#print axioms PhysicalSector.differences
#print axioms PhysicalSector.differences_add
#print axioms PhysicalSector.differences_shift
#print axioms PhysicalSector.differences_zero
#print axioms PhysicalSector.spatial
#print axioms PhysicalSector.spatial_add
#print axioms PhysicalSector.shifts_spatial
#print axioms PhysicalSector.moved
#print axioms PhysicalSector.moved_support
#print axioms PhysicalSector.moved_ordered
end PhysicalSector
