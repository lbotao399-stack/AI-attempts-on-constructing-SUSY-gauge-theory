import LocalBounds.Table

/-!
# Spatial differentiability of the bounded test parameter

The derivative is bounded using the physical spectral cone. The bound
for the double series is uniform in the translation variable.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

def Compose.vectorWeights (w : Spacetime) (i : Fin 4) : ℂ := (w i : ℂ) * Complex.I

theorem Compose.vector_orbit (he : 0 < e) (T : OpH) (w : Spacetime) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (m.tr e).orbit T (u • w))
      (partialSum g he.le (vectorWeights w) ((m.tr e).orbit T (t • w))) t := by
  let d := fderiv ℝ ((m.tr e).orbit T) (t • w)
  have h : HasFDerivAt ((m.tr e).orbit T) d (t • w) :=
    ((m.tr e).differentiable T _).hasFDerivAt
  have eq : d w = partialSum g he.le (vectorWeights w) ((m.tr e).orbit T (t • w)) := by
    conv_lhs => rw [← spacetime_sum w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,(h.hasLineDerivAt _).unique (orbit_bracket g he T i _),
      ← Complex.coe_smul,smul_smul]
    rfl
  have r := (hasDerivAt_id' t).smul_const w
  rw [one_smul] at r
  rw [← eq]
  exact h.comp_hasDerivAt t r

def Compose.tableVelocity (w : Spacetime) (p : ℕ × ℕ) (t : ℝ) : OpH :=
  let d := Chart.cap p.1 p.2
  let T := (m.tr d).orbit (A.block d) (t • w)
  tableWeight (A.order+3) p • (s.panel p.1 *
    partialSum g (Chart.cap_pos p.1 p.2).le (vectorWeights w) T * s.panel p.2)

theorem Compose.table_derivative (w : Spacetime) (p : ℕ × ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => tableTerm m A (u • w) p) (tableVelocity g A w p t) t := by
  let d := Chart.cap p.1 p.2
  have h := vector_orbit g (Chart.cap_pos p.1 p.2) (A.block d) w t
  exact ((h.const_mul (s.panel p.1)).mul_const (s.panel p.2)).const_smul _

def Compose.velocityCost (A : Point s) (w : Spacetime) :=
  (2 * (∑ i, ‖vectorWeights w i‖)) * Chart.cost A

theorem Compose.table_velocity_bound (w : Spacetime) (p : ℕ × ℕ) (t : ℝ) :
    ‖tableVelocity g A w p t‖ ≤ velocityCost A w * tableBound p := by
  let d := Chart.cap p.1 p.2
  let T := (m.tr d).orbit (A.block d) (t • w)
  let K := 2 * (∑ i, ‖vectorWeights w i‖)
  have hd : 0 < d := Chart.cap_pos _ _
  have hk : 0 ≤ K := by unfold K; positivity
  have hc : 0 ≤ velocityCost A w := mul_nonneg hk (Chart.cost_nonneg A)
  have h : ‖T‖ ≤ Chart.cost A * d^A.order := by
    refine ((m.tr d).bound _ _).trans ((A.bound hd).trans ?_)
    rw [Chart.cost,mul_assoc,← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) A.nonneg
    unfold d Chart.cap
    linarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2]
  refine table_weigh hc ((block_norm _ _ _ (s.panel_contract _) (s.panel_contract _)).trans ?_)
  have bound : ‖partialSum g hd.le (vectorWeights w) T‖ ≤ K * d * ‖T‖ :=
    (partial_cost (T := 1) g hd (fun i => Commute.one_left _) le_rfl T).1
  refine bound.trans ((mul_le_mul_of_nonneg_left h (mul_nonneg hk hd.le)).trans_eq ?_)
  change K * d * (Chart.cost A * d^A.order) = (K * Chart.cost A) * d^(A.order+1)
  rw [pow_succ]
  ring

theorem Compose.table_smooth (w : Spacetime) (t : ℝ) :
    HasDerivAt (fun u : ℝ => tableValue m A (u • w)) (∑' p, tableVelocity g A w p t) t :=
  hasDerivAt_tsum (g:=fun p u => tableTerm m A (u • w) p) (g':=tableVelocity g A w)
    (y₀:=0) (table_summable.mul_left (velocityCost A w))
    (table_derivative g A w) (table_velocity_bound g A w) (table_sum A m _) t

#print axioms XuGap.Compose.vector_orbit
#print axioms XuGap.Compose.table_derivative
#print axioms XuGap.Compose.table_velocity_bound
#print axioms XuGap.Compose.table_smooth
end XuGap
