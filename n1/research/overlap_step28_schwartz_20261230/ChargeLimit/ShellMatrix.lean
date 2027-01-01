import ChargeLimit.ShellBilinear

/-! The exact free block of the vacuum Hessian in the link and colour basis. -/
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

def H (N : ℕ+) := matrix (energy (1:GaugeField N))

def inverse (N : ℕ+) : Matrix (I N) (I N) ℝ := (H N)⁻¹

def kernel (N : ℕ+) := L.green L.zero_le (L.origin (N:=N))

include L in
lemma entry (i j : I N) :
    4 * H N i j = block c 0 0 (unit (idx N j)) (idx N i) := by
  rw [H,Asymptotic.Gaussian.entries,Chart.block_apply,Chart.mask_apply,if_neg (away i)]
  have hs : hessian (cost N) 0 (basis _ i) (basis _ j) =
      hessian (cost N) 0 (basis _ j) (basis _ i) :=
    (cost_smooth N).contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  have hh := joint L (basis _ j) (basis _ i)
  rw [extend_axis,extend_axis,← hs] at hh
  exact hh.symm

lemma inverse_left (X : Matrix (I N) (I N) ℝ) (h : X * H N = 1) :
    inverse N = X := Matrix.inv_eq_left_inv h

end ChargeLimit.FreeHessian
