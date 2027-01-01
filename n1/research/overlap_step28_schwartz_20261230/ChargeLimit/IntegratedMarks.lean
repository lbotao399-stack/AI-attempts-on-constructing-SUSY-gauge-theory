import ChargeLimit.IntegratedColor

/-! Smooth numerator derivatives for the two contributions to a turned Wilson factor. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Equation (spot)
open Adapter (legacy)
open Tree (pulse)
variable {g : Fields N → ℝ} (r : Bool) (e : Edge N) (a : Fin 3)

lemma strike_smooth (hg : ContDiff ℝ 3 g) : ContDiff ℝ 2 (strike r e a g) := by
  have h : ContDiff ℝ 2 (fun X => side r (pulseMatrix r e a) X) := by
    cases r
    · exact contDiff_const.mul contDiff_id
    exact contDiff_id.mul contDiff_const
  exact (hg.fderiv_right (by norm_num : (2:WithTop ENat)+1 ≤ 3)).clm_apply h

variable (K : Force.Collar c)

def bulkMark (X : Fields N) := -4 * (cutoff K X * strike r e a energy X)

def edgeMark (X : Fields N) := 4 * strike r e a (cutoff K) X

lemma bulk_smooth : ContDiff ℝ 2 (bulkMark r e a K) :=
  contDiff_const.mul ((cutoff_smooth K N).mul (strike_smooth r e a (energy_regular 3 N)))

lemma edge_smooth : ContDiff ℝ 2 (edgeMark r e a K) :=
  contDiff_const.mul (strike_smooth r e a (cutoff_regular 3 K N))

lemma Balanced.scale (h : Balanced g) (s : ℝ) : Balanced (fun X => s*g X) := by
  intro F
  simp only [← mul_add,h F,mul_zero]

lemma bulk_balance : Balanced (bulkMark r e a K) :=
  (with_cutoff K (strike_balance r e a (energy_smooth N) (energy_invariant N))).scale _

lemma edge_balance : Balanced (edgeMark r e a K) :=
  (strike_balance r e a (cutoff_smooth K N) (cutoff_invariant K N)).scale _

end Model

end ChargeLimit.Thermal
