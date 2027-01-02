import ExactContacts.FluxTransport

/-! # The translated fundamental plaquette with its exact center sign -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

theorem center_comm (k : ℤ) (g : U) : Commute (centralMinus ^ k) g :=
  (show Commute centralMinus g from centralMinus_central g).zpow_left k

theorem signed_mul (k l : ℤ) (g h : U) :
    centralMinus ^ k * g * (centralMinus ^ l * h) = centralMinus ^ (k+l) * (g*h) := by
  rw [zpow_add,(center_comm l g).symm.mul_mul_mul_comm]

theorem signed_div (k l : ℤ) (g h : U) :
    centralMinus ^ k * g * (centralMinus ^ l * h)⁻¹ = centralMinus ^ (k-l) * (g*h⁻¹) := by
  rw [mul_inv_rev,← (center_comm l h).inv_left.inv_right.eq,
    ← zpow_neg,signed_mul,sub_eq_add_neg]

theorem product_seam (A : Config n) (x : Site n) {i j : Fin 4} (h : i ≠ j) :
    unitaryLink (seam A (x,i)) * unitaryLink (seam A (advance x i,j)) *
      (unitaryLink (seam A (advance x j,i)))⁻¹ * (unitaryLink (seam A (x,j)))⁻¹ =
    crossing (wind x i) (wind x j) * coverSquare A x i j :=
  Units.ext (plaquette_conversion A x i j h)

theorem move_cover (d : Fin 4 → ℤ) (A : Config n) (x : Site n) {i j : Fin 4} (h : i ≠ j) :
    coverSquare (move d A) x i j = coverSquare A (shiftSite d x) i j := by
  apply mul_left_cancel (a:=crossing (wind x i) (wind x j))
  rw [←product_seam _ _ h,move_link,move_link,move_link,move_link,step_shift,step_shift,
    signed_mul,signed_div,signed_div,product_seam _ _ h,←mul_assoc,signed_sheet d x h]

theorem move_square (d : Fin 4 → ℤ) (A : Config n) (x : Site n) {i j : Fin 4} (h : i ≠ j) :
    plaquette (Magnetic.lift (move d A)) (Magnetic.embed x) i j =
      plaquette (Magnetic.lift A) (Magnetic.embed (shiftSite d x)) i j := by
  rw [square_eq,square_eq,move_cover _ _ _ h]

theorem move_density (d : Fin 4 → ℤ) (β : ℝ) (A : Config n) :
    Magnetic.gaugeDensity β (move d A) = Magnetic.gaugeDensity β A := by
  unfold Magnetic.gaugeDensity
  conv_rhs => rw [← Equiv.prod_comp (shiftSite d)]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j _ => ?_
  split
  · next h => rw [move_square d A x h.ne]
  · rfl

end ExactContacts.FluxShift
