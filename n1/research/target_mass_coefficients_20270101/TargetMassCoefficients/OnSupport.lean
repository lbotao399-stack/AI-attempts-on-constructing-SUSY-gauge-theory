import TargetMassCoefficients.Bound

/-! When the index condition holds, the entire odd contribution vanishes on the Wilson support. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

theorem odd_point (β : ℝ) (s : OnSupport N c) (U : GaugeField (N * 2)) :
    price β c 1 U = 0 := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [price, jetDensity, hw]
  obtain ⟨h, k, hk⟩ := s β U hw
  have g := centeredPoint_first_zero (opposite N) (fermionLinks U) h k hk
  rw [centeredPoint, DoubledMassNativeJets.point_coeff _ _ 1
    (le_trans (show 1 ≤ 2 by decide) (component_card_two N))] at g
  rw [price, jetDensity, mul_div_assoc]
  change (wilsonWeight β c U : ℂ) * (berezin (gaussian
    (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) *
    quad (onSpin chargeConj * (1 - overlap (opposite N) (fermionLinks U))) ^ 1) /
      ((1 : ℕ).factorial : ℂ)) / vacuumZ N β c = 0
  rw [g, mul_zero, zero_div]

theorem on_support (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N * 2)) :
    sizePair β c U ^ 2 = ‖price β c 0 U‖ *
      (12 * Fintype.card (Paper.Lattice N) * ‖price β c 0 U‖ + 4 * ‖price β c 2 U‖) := by
  rw [sizePair, Real.sq_sqrt (by positivity), point_square β hc,
    odd_point β s U, norm_zero, dimension]
  ring

theorem no_atom (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (U : GaugeField (N * 2)) (h : price β c 0 U = 0) :
    raw β c U = 0 := by
  have g := point_square β hc U
  rw [h, odd_point β s U, norm_zero] at g
  ring_nf at g
  have z := Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg ‖raw β c U i j‖)) |>.mp g
  ext i j
  have w := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖raw β c U i j‖)
    |>.mp (z i (Finset.mem_univ _)) j (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp w)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.odd_point
#print axioms TargetMassCoefficients.on_support
#print axioms TargetMassCoefficients.no_atom
