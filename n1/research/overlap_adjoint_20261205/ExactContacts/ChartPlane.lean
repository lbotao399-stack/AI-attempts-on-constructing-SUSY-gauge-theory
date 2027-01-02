import ExactContacts.MatrixSection
import ExactContacts.ChartDistance

/-!
# Clearing the quaternion denominator, including its zero
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {q : ℝ → Fin 4 → ℝ}

def AffineRow (q : ℝ → Fin 4 → ℝ) := ∀ i, Degree 1 (fun t => (q t i:ℂ))

theorem quadratic_radius (h : AffineRow q) : Quadratic fun t => radiusSq (q t) := by
  simp only [Quadratic,radiusSq,Complex.ofReal_sum,Complex.ofReal_pow]
  exact Degree.sum _ (fun i t => (q t i:ℂ)^2) fun i _ => (h i).pow 2

theorem affine_entry (h : AffineRow q) (i j : Fin 2) :
    Degree 1 (fun t => row (q t) i j) := by
  have e (l m : Fin 4) : Degree 1 (fun t => (q t l:ℂ)+(q t m:ℂ)*Complex.I) := by
    simp_rw [mul_comm _ Complex.I]
    exact (h l).add ((h m).scale _)
  fin_cases i <;> fin_cases j
  · exact e 0 1
  · exact e 2 3
  · exact (e 2 3).conjugate.neg
  · exact (e 0 1).conjugate

theorem step_clear (v : Fin 4 → ℝ) :
    (radiusSq v : ℂ) • fundamental (step v) = row v * row v := by
  by_cases b : 0 < radiusSq v
  · rw [step_matrix _ b,smul_smul,mul_inv_cancel₀ (by exact_mod_cast b.ne'),one_smul]
  have e : radiusSq v = 0 := le_antisymm (le_of_not_gt b) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have a : row v = 0 := XuGap.MagneticGrid.paired_null (row_pair v) (by rw [row_det,e,Complex.ofReal_zero])
  rw [e,a,Complex.ofReal_zero,zero_smul,zero_mul]

theorem step_plane (h : AffineRow q) :
    Plane (fun t => radiusSq (q t)) 1 fun t => fundamental (step (q t)) := by
  intro i j
  unfold Section
  simp only [pow_one,← smul_eq_mul,←Matrix.smul_apply, step_clear,Matrix.mul_apply]
  exact Degree.sum _ (fun l t => row (q t) i l * row (q t) l j)
    fun l _ => (affine_entry h i l).mul (affine_entry h l j)

end ExactContacts.Fluctuation
