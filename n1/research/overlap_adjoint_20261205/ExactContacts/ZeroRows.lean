import ExactContacts.MassMatrix
import XuGap.CenteredAction
import XuGap.CrossedKernel

/-!
# Zero modes from an ordered word in one chirality

The last-row functional is represented by (1-D) applied to the
raw cofactor vector. Project it onto the chirality of the other
rows. The Ginsparg-Wilson identity puts this projected vector
in the kernel of D, even if the vacuum Pfaffian vanishes.
-/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

variable {D G : Op n}

/-- Either choice of sign of the fixed grading is allowed. -/
structure GW (D G : Op n) : Prop where
  skew : (charge * D)ᵀ = -(charge * D)
  flip : D * G * (1-D) = -((1-D) * G * D)
  square : G * G = 1
  symmetric : Gᵀ = G
  commutes : G * charge = charge * G

theorem gw_of_cross
    (s : (charge * D)ᵀ = -(charge * D))
    (w : star D * (1-D) + star (1-D) * D = 0)
    (c : star D * chir = chir * D) : GW D chir := by
  refine ⟨s,?_,chir_sq,grading_transpose,charge_grading⟩
  have d : D * chir = chir * star D := by
    calc
      _ = chir * (chir * D) * chir := by rw [← mul_assoc,chir_sq,one_mul]
      _ = chir * star D := by rw [← c,mul_assoc,mul_assoc,chir_sq,mul_one]
  have b : (1-D) * chir = chir * star (1-D) := by
    rw [sub_mul,star_sub,star_one,mul_sub,d,mul_one,one_mul]
  rw [← add_eq_zero_iff_eq_neg,d,b,mul_assoc,mul_assoc,← mul_add,w,mul_zero]

theorem GW.opposite (h : GW D G) : GW D (-G) where
  skew := h.skew
  flip := by simp only [mul_neg,neg_mul,h.flip]
  square := by rw [neg_mul_neg,h.square]
  symmetric := by rw [Matrix.transpose_neg,h.symmetric]
  commutes := by rw [neg_mul,mul_neg,h.commutes]

theorem GW.project (h : GW D G) :
    D * ((1+G) * (1-D)) = (1-D) * (1-G) * D := by
  rw [← mul_assoc,mul_add,add_mul,mul_one,h.flip]
  noncomm_ring

def step (i : Slot n) := centered charge (unitRow i)

def stack (l : List (Slot n)) : Bra (Slot n) := l.foldr (fun i w => step i w) 1

theorem stack_nil : stack (n := n) [] = 1 := rfl

theorem stack_cons (i : Slot n) (l : List (Slot n)) :
    stack (i :: l) = step i (stack l) := rfl

def Pure (G : Op n) (l : List (Slot n)) : Prop :=
  ∀ i ∈ l, G *ᵥ unitRow i = unitRow i

theorem Pure.remove_same {l : List (Slot n)} (p : Pure G l) (z : Test (Slot n)) :
    remove (z ᵥ* G) (stack l) = remove z (stack l) := by
  induction l with
  | nil => rw [stack_nil,remove_empty,remove_empty]
  | cons i l ih =>
    rw [stack_cons,step,remove_centered,remove_centered,← Matrix.dotProduct_mulVec,
      p i (List.mem_cons_self ..),ih (fun j e => p j (List.mem_cons_of_mem _ e))]

variable [NeZero n]

def column (D G : Op n) (w : Bra (Slot n)) :=
  (1+G) *ᵥ (1-D) *ᵥ probes (gaussian (charge * D)) w

omit [NeZero n] in
theorem charge_cancel (x : Test (Slot n)) : charge *ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro e
    have h := congrArg (fun y => (-charge : Op n) *ᵥ y) e
    simpa only [Matrix.mulVec_mulVec,charge_inverse,Matrix.one_mulVec,Matrix.mulVec_zero] using h
  · rintro rfl; exact Matrix.mulVec_zero _

theorem probe_remove (h : GW D G) (z : Test (Slot n)) (w : Bra (Slot n)) :
    gaussian (charge * D) (remove z w) =
      z ⬝ᵥ ((charge * D) *ᵥ probes (gaussian (charge * D)) w) := by
  rw [← gaussian_contact _ (skew_ordered h.skew),probe_read,Matrix.dotProduct_mulVec]

theorem same_projector (h : GW D G) {l : List (Slot n)} (p : Pure G l) :
    G *ᵥ D *ᵥ probes (gaussian (charge * D)) (stack l) =
      D *ᵥ probes (gaussian (charge * D)) (stack l) := by
  apply sub_eq_zero.mp
  apply (charge_cancel _).mp
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← h.commutes,← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ charge D,sub_eq_zero]
  refine dotProduct_eq _ _ fun z => ?_
  rw [dotProduct_comm,dotProduct_comm _ z,Matrix.dotProduct_mulVec,← probe_remove h,
    ← probe_remove h,p.remove_same]

theorem in_kernel (h : GW D G) {l : List (Slot n)} (p : Pure G l) :
    D *ᵥ column D G (stack l) = 0 := by
  rw [column,Matrix.mulVec_mulVec _ (1+G),Matrix.mulVec_mulVec,h.project,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.sub_mulVec (1 : Op n) G,
    Matrix.one_mulVec,same_projector h p,sub_self,Matrix.mulVec_zero]

theorem column_fixed (h : GW D G) (w : Bra (Slot n)) :
    G *ᵥ column D G w = column D G w := by
  rw [column,Matrix.mulVec_mulVec,mul_add,mul_one,h.square,add_comm G]

end ExactContacts.Marked
