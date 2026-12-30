import MagneticLift

/-! The real half-angle on a periodic bond, with the transition term on a wrap. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def wrapX (x : Site N) (i : Axis) : ℝ := if x i = -1 then 1 else 0

def increment (x : Site N) (i : Axis) := 1 - N.val * wrapX x i

theorem coordinate_step (x : Site N) (i : Axis) :
    (((x+step i : Site N) i).val : ℝ) - ((x i).val : ℝ) = increment x i := by
  have p : ((x i + 1).val : ℕ) = ((x i).val + 1) % N.val := by
    rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]
  have top : (x i).val + 1 ≤ N.val := ZMod.val_lt _
  have h : (x+step i : Site N) i = x i + 1 := by simp
  rw [h,increment,wrapX]
  rcases top.eq_or_lt with eq|lt
  · rw [eq,Nat.mod_self] at p
    have e : x i = -1 := eq_neg_iff_add_eq_zero.mpr ((ZMod.val_eq_zero _).mp p)
    have r : ((x i).val:ℝ) + 1 = (N.val:ℝ) := by exact_mod_cast eq
    rw [if_pos e,p,← r,Nat.cast_zero]
    ring
  rw [Nat.mod_eq_of_lt lt] at p
  have e : x i ≠ -1 := fun e => by rw [eq_neg_iff_add_eq_zero.mp e,ZMod.val_zero] at p; omega
  rw [if_neg e,p,Nat.cast_add,Nat.cast_one]
  ring

def strand (l : Label) (x : Site N) (j k : Axis) : ℝ :=
  (upperM l k j : ℝ) - N.val * wrapX x j * (upperM l j k : ℝ)

def strength (N : Side) := Real.pi / (N.val:ℝ)^2

def angle (l : Label) (α : Axis → ℝ) (e : Edge (Site N)) : ℝ :=
  strength N * ∑ k : Axis, strand l e.1 e.2 k * (e.1 k).val + α e.2 / (2*N.val)

theorem angle_step (l : Label) (α : Axis → ℝ) (x : Site N) (i j : Axis) (h : i ≠ j) :
    angle l α (x+step i,j) - angle l α (x,j) =
      strength N * (strand l x j i * increment x i) := by
  simp only [angle,add_sub_add_right_eq_sub,← mul_sub,← Finset.sum_sub_distrib]
  have stable (k : Axis) : strand l (x+step i) j k = strand l x j k := by
    simp [strand,wrapX,Ne.symm h]
  rw [Fintype.sum_eq_single i]
  · rw [stable,← mul_sub,coordinate_step]
  intro k hk
  simp [stable,hk]

def curl (φ : Edge (Site N) → ℝ) (x : Site N) (i j : Axis) :=
  φ (x,i) + φ (x+step i,j) - (φ (x,j) + φ (x+step j,i))

theorem strength_sq (N : Side) : strength N * (N.val:ℝ)^2 = Real.pi :=
  div_mul_cancel₀ _ (pow_ne_zero _ (nPos N).ne')

theorem angle_curl (l : Label) (α : Axis → ℝ) (x : Site N) (i j : Axis) (h : i ≠ j) :
    curl (angle l α) x i j =
      (strength N - Real.pi * wrapX x i * wrapX x j) * (fluxM l i j : ℝ) := by
  unfold curl
  rw [show ∀ a b c d : ℝ, a+b-(c+d) = (b-c)-(d-a) by intros; ring,
      angle_step _ _ _ _ _ h,angle_step _ _ _ _ _ h.symm]
  rw [← strength_sq N,fluxM,Int.cast_sub,strand,strand,increment,increment]
  ring

theorem strength_pos (N : Side) : 0 < strength N :=
  div_pos Real.pi_pos (pow_pos (nPos N) _)

theorem face_angle_le (N : Side) (l : Label) (i j : Axis) :
    |strength N * (fluxM l i j : ℝ)| ≤ strength N := by
  rw [abs_mul,abs_of_pos (strength_pos _)]
  exact mul_le_of_le_one_right (strength_pos _).le (flux_bound _ _ _)

#print axioms coordinate_step
#print axioms angle_step
#print axioms strength_sq
#print axioms angle_curl
#print axioms strength_pos
#print axioms face_angle_le
end Actual1655.EvenFlux
