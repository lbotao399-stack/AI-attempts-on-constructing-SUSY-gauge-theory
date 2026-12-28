import HeldLower
import XuGap.ActualU1AdjointChordU01

/-!
# Lifted collar and the exact adjoint commutator at the magnetic seam
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Matrix Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
open scoped Matrix.L2OpNorm
variable {n : ℕ} [NeZero n] {β : ℝ} {A : Config n}
open XuGap.NativePTransitions947 (Mat U Shift centralMinus centralMinus_sq)
open XuGap.ActualU1AdjointChordU01 (adjoint_chord_le)

theorem lifted_chord (h : twistedGauge β A ≠ 0) (x : Site n) (i j : Fin 4) (u : i < j) :
    ‖(1:Mat2) - (coverSquare A x i j:Mat)‖ < 1/120 := by
  unfold twistedGauge at h
  have a := prod_ne_zero_iff.mp h x (mem_univ _)
  have b := prod_ne_zero_iff.mp a i (mem_univ _)
  have t := prod_ne_zero_iff.mp b j (mem_univ _)
  rw [planeWeight,if_pos u,plaquetteWeight] at t
  exact collar_chord_lt (special _ (cover_special A x i j)) (right_ne_zero_of_mul t)

theorem seam_adjoint (A : Config n) (x : Site n) (i j : Fin 4) (u : i ≠ j) :
    adMatrix (plaquetteGroup (seam A) x i j) =
      adMatrix (special _ (cover_special A x i j)) := by
  ext r s
  simp only [adMatrix,adjColor,plaquette_group_matrix,plaquette_conversion A x i j u]
  have t (a : ℤ) : centralMinus ^ (2*a) = 1 := by
    rw [_root_.zpow_mul,show centralMinus^(2:ℤ) = 1 by norm_cast; exact centralMinus_sq,_root_.one_zpow]
  let k := wind x i
  let l := wind x j
  unfold crossing
  rcases Int.even_or_odd' (k 0*l 1-l 0*k 1) with ⟨a,e|e⟩
  · unfold k l at e
    rw [e,t,one_mul]
    rfl
  · unfold k l at e
    rw [e,_root_.zpow_add,t,one_mul,zpow_one]
    have q (v : U) : ((centralMinus * v:U):Mat) = -(v:Mat) := neg_one_mul (v:Mat)
    simp only [q,star_neg,mul_neg,neg_mul,neg_neg]
    rfl

theorem lifted_adjoint (h : twistedGauge β A ≠ 0) (x : Site n) (i j : Fin 4) (u : i < j) :
    ‖adMatrix (plaquetteGroup (seam A) x i j) - 1‖ < 1/40 := by
  rw [seam_adjoint A x i j u.ne]
  refine (adjoint_chord_le _).trans_lt ?_
  change 3 * ‖(1:Mat2) - (coverSquare A x i j:Mat)‖ < 1/40
  linarith only [lifted_chord h x i j u]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.lifted_chord
#print axioms XuGap.MagneticGrid.seam_adjoint
#print axioms XuGap.MagneticGrid.lifted_adjoint
