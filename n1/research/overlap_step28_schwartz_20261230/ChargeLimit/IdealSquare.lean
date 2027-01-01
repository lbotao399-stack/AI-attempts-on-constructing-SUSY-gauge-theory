import ChargeLimit.PressureMetric

/-! The Hilbert-Schmidt norm as a function on operator norm matrices. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Schatten

open Matrix
variable {n : Type} [Fintype n] {A B : Matrix n n ℂ}

def vec (A : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

def hs (A : Matrix n n ℂ) := ‖vec A‖

lemma nonneg (A : Matrix n n ℂ) : 0 ≤ hs A := norm_nonneg _

lemma square (A : Matrix n n ℂ) : hs A ^ 2 = Pressure.size A := by
  rw [hs,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Pressure.expand,Finset.sum_comm]
  rfl

lemma rows (A : Matrix n n ℂ) : hs A ^ 2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [square,Pressure.expand,Finset.sum_comm]

lemma adjoint (A : Matrix n n ℂ) : hs (star A) = hs A := by
  apply (sq_eq_sq₀ (nonneg _) (nonneg _)).mp
  rw [square,Pressure.adjoint,square]

lemma zero : hs (0 : Matrix n n ℂ) = 0 := norm_zero

lemma add (A B : Matrix n n ℂ) : hs (A+B) ≤ hs A + hs B := norm_add_le (vec A) (vec B)

lemma negative (A : Matrix n n ℂ) : hs (-A) = hs A := norm_neg (vec A)

lemma scale (z : ℂ) (A : Matrix n n ℂ) : hs (z • A) = ‖z‖ * hs A :=
  norm_smul z (vec A)

lemma real_scale (r : ℝ) (A : Matrix n n ℂ) : hs (r • A) = |r| * hs A := by
  rw [← Complex.coe_smul,scale,Complex.norm_real,Real.norm_eq_abs]

lemma continuous : Continuous (hs (n:=n)) := by
  unfold hs vec
  fun_prop

end ChargeLimit.Schatten
