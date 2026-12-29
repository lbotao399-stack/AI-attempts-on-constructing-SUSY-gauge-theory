import EnergyExact
import TheoryCanonical

/-!
# No smooth unit residual sequence below the edge on the vacuum complement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward GoT.Physical
variable {T : Theory}

theorem below (h : SYM T) {u : ℝ} (hv : AtEnergy T u) : threshold T ≤ u := by
  obtain ⟨v, orth, exc, lim⟩ := hv
  have bound : threshold T - u ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds lim ?_
    intro n
    have unit : ‖(v n : T.H)‖ = 1 := orth.1 n
    have f : EnergyFloor T (threshold T) := (calibrated h).2.2.2.1.1
    have l := f (v n) (exc n)
    rw [unit, one_pow, mul_one] at l
    have t := (Complex.re_le_norm ⟪(v n : T.H),
      (T.U.P 0 (v n) : T.H) - (u : ℂ) • (v n : T.H)⟫_ℂ).trans (norm_inner_le_norm _ _)
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, unit, one_mul] at t
    simp only [Complex.sub_re, Complex.ofReal_re, one_pow, Complex.ofReal_one, mul_one,
      RCLike.ofReal_one] at t
    exact (sub_le_sub_right l u).trans t
  linarith

#print axioms GoT.Energy.below
end GoT.Energy
