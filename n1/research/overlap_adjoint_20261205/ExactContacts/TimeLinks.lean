import ExactContacts.LinkAverage

/-!
# Triangularity of the time plaquettes away from the final time slice
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}

def strips (n : ℕ) :=
  Finset.univ.filter fun l : Link n => 0 < l.2 ∧ l.1.1.val+1 < n

def far (l : Link n) : Link n := (advance l.1 0,l.2)

def timeFace (l : Link n) (A : Config n) := plaq A l.1 0 l.2

omit [NeZero n] in
theorem strip_mem : l ∈ strips n ↔ 0 < l.2 ∧ l.1.1.val+1 < n := by
  simp [strips]

theorem far_injective : Function.Injective (far (n:=n)) := by
  intro l j a
  have b := (advancePerm (n:=n) 0).injective (congrArg Prod.fst a)
  have c := congrArg Prod.snd a
  exact Prod.ext b c

theorem far_time (h : l ∈ strips n) : (far l).1.1.val = l.1.1.val+1 := by
  have e := (strip_mem.mp h).2
  change (l.1.1 + (1:Fin n)).val = _
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt e]

theorem far_not_before (h : l ∈ strips n) (a : j.1.1.val ≤ l.1.1.val) : j ≠ far l := by
  intro e
  rw [e,far_time h] at a
  omega

theorem far_transverse (h : l ∈ strips n) (x : Site n) : (x,0) ≠ far l :=
  fun a => (strip_mem.mp h).1.ne (congrArg Prod.snd a)

theorem timeFace_continuous (l : Link n) : Continuous (timeFace l) := by
  unfold timeFace plaq
  fun_prop

theorem timeFace_free (h : l ∈ strips n) (u : SU2) (A : Config n) :
    timeFace l (rotateLink (far l) u A) = A (l.1,0) * u *
      (A (far l) * (A (advance l.1 l.2,0))⁻¹ * (A l)⁻¹) := by
  change rotateLink (far l) u A (l.1,0) * rotateLink (far l) u A (far l) *
    (rotateLink (far l) u A (advance l.1 l.2,0))⁻¹ * (rotateLink (far l) u A l)⁻¹ = _
  rw [rotateLink_off _ _ (far_transverse h _),rotateLink_at,
    rotateLink_off _ _ (far_transverse h _),rotateLink_off _ _ (far_not_before h le_rfl)]
  simp only [mul_assoc]

theorem timeFace_fixed (h : l ∈ strips n) (a : j.1.1.val ≤ l.1.1.val)
    (d : j ≠ l) (u : SU2) (A : Config n) :
    timeFace j (rotateLink (far l) u A) = timeFace j A := by
  unfold timeFace plaq
  rw [rotateLink_off _ _ (far_transverse h _),
    rotateLink_off _ _ (show (advance j.1 0,j.2) ≠ far l from fun y => d (far_injective y)),
    rotateLink_off _ _ (far_transverse h _),rotateLink_off _ _ (far_not_before h a)]

end ExactContacts.Radial
