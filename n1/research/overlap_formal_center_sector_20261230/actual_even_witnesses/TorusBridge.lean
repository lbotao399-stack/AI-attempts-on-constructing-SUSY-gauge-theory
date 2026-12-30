import Cubical
import ChangeFaces
import SheetPeriods

/-! Identify the cubical cochain contraction with the actual finite torus
of signed SU(2) links. The coordinate ranges include every positive side. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Transport Actual1655.Spectral
namespace Actual1655.EvenFlux

def side (n : ℕ) : Side := ⟨n+1,Nat.succ_pos n⟩

variable {n : ℕ}

def reorder (b : Faces (side n)) : Torus.Face n := fun i j x => b x i j

def edgeOrder (z : Signs (side n)) : Torus.Edge n := fun i x => z (x,i)

def edgeSigns (a : Torus.Edge n) : Signs (side n) := fun xi => a xi.2 xi.1

def primitive (b : Faces (side n)) : Signs (side n) :=
  edgeSigns (Torus.fixSheets (reorder b))

theorem reorder_injective : Function.Injective (reorder (n:=n)) := by
  intro b c h
  funext x i j
  exact congrFun (congrFun (congrFun h i) j) x

theorem tick_next (t : Torus.Tick n) : Torus.next t = (t + 1 : Fin (n+1)) := by
  apply Fin.ext
  rw [Fin.val_add_one]
  unfold Torus.next
  by_cases ht : t = Fin.last n
  · subst t
    simp
  · have lt : t.val < n := by
      have ne : t.val ≠ n := fun h => ht (Fin.ext h)
      omega
    rw [dif_pos lt,if_neg ht]

theorem tick_last (t : Torus.Tick n) :
    Torus.last t = true ↔ (t : Per (side n)) = -1 := by
  rw [Torus.last,decide_eq_true_eq]
  change t.val = n ↔ t = (-1 : Fin (n+1))
  have neg : (-1 : Fin (n+1)).val = n := ZMod.val_neg_one n
  rw [Fin.ext_iff,neg]

theorem go_step (i : Axis) (x : Site (side n)) :
    Torus.go i x = (x + step i : Site (side n)) := by
  funext j
  rw [Torus.go,Pi.add_apply,step_apply]
  by_cases h : j = i
  · subst j
    rw [Torus.atPut,if_pos rfl]
    exact tick_next _
  · rw [Torus.offPut _ h,if_neg h,add_zero]

theorem reorder_change (b : Faces (side n)) (z : Signs (side n)) :
    Torus.shift (reorder b) (edgeOrder z) = reorder (changeFaces b z) := by
  funext i j x
  simp only [reorder,changeFaces,coboundary,Torus.shift,Torus.curl,Torus.D,edgeOrder,
    go_step,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem reorder_sheets (p : Axis → Axis → Bool) :
    reorder (n:=n) (sheets p) = Torus.sheets p := by
  funext i j x
  apply Bool.eq_iff_iff.mpr
  simp only [reorder,sheets,Torus.sheets,Torus.panel,Bool.and_eq_true,tick_last]
  split
  · next h => exact ⟨fun v => ⟨h,v⟩,fun v => v.2⟩
  · next h => exact ⟨fun v => (Bool.false_ne_true v).elim,fun v => (h v.1).elim⟩

theorem reorder_closed (b : Faces (side n)) (sym : SymmetricFaces b)
    (diag : ∀ x i, b x i i = false) (cube : CubeClosed b) :
    Torus.Closed (reorder b) := by
  refine ⟨fun i x => diag x i, fun i j => funext (fun x => sym x i j), ?_⟩
  intro i j k x
  simp only [Torus.D,reorder,go_step]
  by_cases ij : i = j
  · subst j
    simp [diag]
  by_cases jk : j = k
  · subst k
    simp [diag]
  by_cases ki : k = i
  · subst k
    simp only [diag,Bool.xor_self,Bool.false_xor]
    rw [sym _ j i,sym x j i]
  have h := cube x i j k ij jk ki
  rw [sym x k i,sym _ k i] at h
  have reorder_xor : ∀ a b c d e f : Bool,
      ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = false →
        (d ^^ c) = ((f ^^ e) ^^ (b ^^ a)) := by decide
  exact reorder_xor _ _ _ _ _ _ h

theorem sheet_reduce (b : Faces (side n)) (sym : SymmetricFaces b)
    (diag : ∀ x i, b x i i = false) (cube : CubeClosed b) :
    changeFaces b (primitive b) = sheets (Torus.periods (reorder b)) := by
  apply reorder_injective
  rw [← reorder_change,reorder_sheets]
  exact Torus.explicitPrimitive (reorder_closed b sym diag cube)

theorem period_structure (b : Faces (side n)) (sym : SymmetricFaces b)
    (diag : ∀ x i, b x i i = false) (cube : CubeClosed b) :
    (∀ i j, Torus.periods (reorder b) i j = Torus.periods (reorder b) j i) ∧
      (∀ i, Torus.periods (reorder b) i i = false) := by
  have h := reorder_closed b sym diag cube
  have t := Torus.changeClosed h (Torus.fixSheets (reorder b))
  rw [Torus.explicitPrimitive h] at t
  constructor
  · intro i j
    simpa only [Torus.sheets,Torus.panel,Torus.corner,Torus.last,Fin.val_last,
      decide_true,Bool.true_and] using congrFun (t.symm i j) (Torus.corner n)
  · intro i
    simpa only [Torus.sheets,Torus.panel,Torus.corner,Torus.last,Fin.val_last,
      decide_true,Bool.true_and] using t.diag i (Torus.corner n)

theorem sheet_representative (b : Faces (side n)) (sym : SymmetricFaces b)
    (diag : ∀ x i, b x i i = false) (cube : CubeClosed b) :
    ∃ (z : Signs (side n)) (p : Axis → Axis → Bool), changeFaces b z = sheets p ∧
      (∀ i j, p i j = p j i) ∧ (∀ i, p i i = false) :=
  ⟨primitive b,Torus.periods (reorder b),sheet_reduce b sym diag cube,
    period_structure b sym diag cube⟩

theorem same_periods_iff (b c : Faces (side n)) (sb : SymmetricFaces b) (sc : SymmetricFaces c)
    (db : ∀ x i, b x i i = false) (dc : ∀ x i, c x i i = false)
    (hb : CubeClosed b) (hc : CubeClosed c) :
    (∃ z, changeFaces b z = c) ↔ Torus.periods (reorder b) = Torus.periods (reorder c) := by
  rw [← Torus.classify (reorder_closed b sb db hb) (reorder_closed c sc dc hc)]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨edgeOrder z,reorder_change b z⟩
  · rintro ⟨a,ha⟩
    refine ⟨edgeSigns a, reorder_injective ?_⟩
    rw [← reorder_change]
    exact ha

#print axioms reorder_injective
#print axioms tick_next
#print axioms tick_last
#print axioms go_step
#print axioms reorder_change
#print axioms reorder_sheets
#print axioms reorder_closed
#print axioms sheet_reduce
#print axioms period_structure
#print axioms sheet_representative
#print axioms same_periods_iff
end Actual1655.EvenFlux
