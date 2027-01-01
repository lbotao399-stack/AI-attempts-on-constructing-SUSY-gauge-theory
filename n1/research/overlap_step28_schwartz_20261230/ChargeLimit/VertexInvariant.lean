import ChargeLimit.VertexConjugate

/-! The unminimized logarithmic determinant is invariant under all three colour flips. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

lemma panel_sign (a : Fin 3) (X : Chart.Field N) (i j : I N) :
    parity a i.2 * panel (flip a X) i j * parity a j.2 = panel X i j := by
  have hh := mixed_sign a X (basis _ i) (basis _ j)
  simp only [axis_sign,map_smul,smul_apply,smul_eq_mul] at hh
  rw [panel,panel,Asymptotic.Gaussian.entries,Asymptotic.Gaussian.entries,← hh]
  ring

lemma det_sign {B D : Links E → ℝ} (s : Axis E → ℝ) (hs : ∀ i, s i * s i = 1)
    (h : ∀ i j, s i * matrix B i j * s j = matrix D i j) :
    determinant B = determinant D := by
  have hm : Matrix.diagonal s * matrix B * Matrix.diagonal s = matrix D := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,h]
  have he : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    simp only [Matrix.diagonal_mul_diagonal,hs,Matrix.diagonal_one]
  unfold Asymptotic.Gaussian.determinant
  rw [← hm,Matrix.det_mul,Matrix.det_mul,mul_comm _ (matrix B).det,mul_assoc,
    ← Matrix.det_mul,he,Matrix.det_one,mul_one]

lemma potential_flip (a : Fin 3) (X : Chart.Field N) : potential (flip a X) = potential X := by
  unfold potential
  apply congrArg Real.log
  exact det_sign (B:=shifted (flip a X)) (D:=shifted X) (fun i => parity a i.2) (fun i => by unfold parity; split <;> norm_num)
    (panel_sign a X)

end ChargeLimit.FreeHessian
