import ExactContacts.GaugeCost
import ExactContacts.MassEntries

/-!
# One holomorphic determinant for any choice of complementary rows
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
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}

def rowSigns (s : Finset (Slot n)) : Op n :=
  Matrix.diagonal fun i => if i ∈ s then (-1:ℂ) else 1

omit [NeZero n] in
theorem rowSigns_unit (s : Finset (Slot n)) : star (rowSigns s) * rowSigns s = 1 := by
  rw [rowSigns,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases w : i ∈ s <;> simp [w]
  simp [h]

omit [NeZero n] in
theorem switch_affine (s : Finset (Slot n)) (D : Op n) :
    switched D s = (1/2:ℂ) • (1:Op n) + rowSigns s * (D - (1/2:ℂ) • (1:Op n)) := by
  ext i j
  rw [switch_row,Matrix.add_apply,rowSigns,Matrix.diagonal_mul]
  split <;> simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

omit [NeZero n] in
theorem switch_diff (s : Finset (Slot n)) :
    Differentiable ℂ (fun D : Op n => (switched D s).det) := by
  simp only [switch_affine]
  exact det_differentiable.comp ((differentiable_const _).add
    ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _))))

theorem switch_bound (s : Finset (Slot n)) (D : Op n) (b : ‖D‖ ≤ 897) :
    ‖(switched D s).det‖ ≤ ((898:ℝ)^12)^(n^4) := by
  have t : ‖(1/2:ℂ) • (1:Op n)‖ = 1/2 := by rw [norm_smul]; norm_num
  rw [←pow_mul,←show Fintype.card (Slot n) = 12*n^4 by simp [Slot,Site]; ring]
  apply det_op _ (by norm_num)
  rw [switch_affine]
  refine (norm_add_le _ _).trans ?_
  rw [t]
  refine (add_le_add_left ((norm_mul_le _ _).trans ?_) _).trans
    (show (1/2:ℝ) + (897+1/2) ≤ 898 by norm_num)
  rw [XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (rowSigns_unit _),one_mul]
  exact (norm_sub_le _ _).trans (by linarith)

end ExactContacts.Radial
