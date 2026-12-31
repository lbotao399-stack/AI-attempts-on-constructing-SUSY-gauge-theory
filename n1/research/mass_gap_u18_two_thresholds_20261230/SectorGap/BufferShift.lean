import SectorGap.BoxTranslation
import Recon.Stmt.Scalar

/-!
# A comparison for the scalar on a buffered coupling interval

Increasing the bound on the remainder leaves the trajectory, its
running coupling and the shift unchanged. This provides room at both
ends of the coupling interval. The reverse disk comparison needs
a witness at the longer period. We obtain it from the count of zeros.
-/

noncomputable section
open Set LatticeGap LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
open ZeroGrid

variable (s : Schedule)

def buffer : Schedule := { s with
  E := s.E + s.cost
  e := add_nonneg s.e s.cost_pos.le
  high := fun N => (s.high N).trans (le_add_of_nonneg_right s.cost_pos.le) }

theorem width : s.buffer.cost = 2*s.cost := by
  change (slope+s.B)*Real.log 3 + (s.E + s.cost) = _
  rw [← add_assoc,← show s.cost = (slope+s.B)*Real.log 3 + s.E from rfl,two_mul]

theorem same (x : ℝ) : s.buffer.family.tr x = s.family.tr x := rfl

theorem room : s.buffer.family.lo + 4*s.cost ≤ s.buffer.family.hi := by
  change 0 + 4*s.cost ≤ 2*s.buffer.cost
  rw [s.width]
  linarith

theorem buffered_shift : CouplingShift s.buffer.family 1 1 s.cost := by
  intro i N x hx
  have m : 0+s.cost ≤ x := hx.1
  have u := s.offset_bounds N
  refine ⟨x-s.offset N,⟨by linarith,by linarith [increment]⟩,?_⟩
  change (s.family.tr x).β (i+1) N = (s.family.tr (x-s.offset N)).β i (N+1)
  rw [s.at_real _ _ (by linarith [s.cost_pos] : 0 ≤ x),
    s.at_real _ _ (by linarith : 0 ≤ x-s.offset N)]
  unfold offset
  ring

variable {s : Schedule} (L : Listing s.buffer.drive)

theorem scalar_shift (c : L.Count) (r : L.Relative) :
    Recon.ScalarShift L.scalar.disk 1 1 s.cost := by
  obtain ⟨A,h⟩ := L.count_iff.mp c
  obtain ⟨M,b⟩ := cap L r
  refine ⟨3*A,fun i N x hx y hy eq => ?_⟩
  have m : 0+s.cost ≤ x := hx.1
  have p : 0 ≤ x := by linarith [s.cost_pos]
  have n : 0 ≤ y := by linarith [hy.1]
  change (s.family.tr x).β (i+1) N = (s.family.tr y).β i (N+1) at eq
  rw [s.at_real _ _ p,s.at_real _ _ n] at eq
  have g : (x:ℂ) + -(s.offset N:ℂ) = (y:ℂ) := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_add]
    exact congrArg Complex.ofReal (by unfold offset; linarith)
  have off : ‖-(s.offset N:ℂ)‖ ≤ s.buffer.drive.R/8 := by
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (increment.le.trans (s.offset_bounds N).1)]
    change _ ≤ 16*s.buffer.cost/8
    rw [s.width]
    linarith [s.cost_pos,(s.offset_bounds N).2]
  have zx : ‖(x:ℂ)‖ ≤ s.buffer.drive.R/8 := by
    rw [Complex.norm_real,Real.norm_of_nonneg p]
    exact hx.2.trans s.buffer.drive.hi
  have raw (z : ℂ) :
      Complex.exp (L.scalar.W (i+1) N z) * L.scalar.disk.F (i+1) N z =
      Complex.exp (L.scalar.W i (N+1) (z + -(s.offset N:ℂ))) *
        L.scalar.disk.F i (N+1) (z + -(s.offset N:ℂ)) := by
    have e := (s.buffer.z_equal i N (z + -(s.offset N:ℂ))).1
    rw [show z + -(s.offset N:ℂ) + (s.buffer.offset N:ℂ) = z from
      neg_add_cancel_right z (s.offset N:ℂ)] at e
    rw [L.scalar.formulas.F_def,L.scalar.formulas.F_def,← mul_assoc,← mul_assoc,
      ← Complex.exp_add,← Complex.exp_add,add_neg_cancel,add_neg_cancel]
    exact congrArg (Complex.exp 0 * ·) e.symm
  have q := Multiplier.shifted_price s.buffer.drive.pos off
    (b (i+1) N).1 (b i (N+1)).1 (L.scalar.hol (i+1) N) (L.scalar.hol i (N+1)) raw
    (L.ordinary_bound (i+1) N) (L.ordinary_bound i (N+1)) (h (i+1) N) zx
  rw [g] at q
  exact q

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.width
#print axioms SectorGap.BareRunning.Schedule.same
#print axioms SectorGap.BareRunning.Schedule.room
#print axioms SectorGap.BareRunning.Schedule.buffered_shift
#print axioms SectorGap.BareRunning.Schedule.scalar_shift
