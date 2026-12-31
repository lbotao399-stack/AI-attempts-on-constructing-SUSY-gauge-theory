import IndexTransport.Phases

/-! The changed shifts form a Wilson frame with the original spin matrices. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {n : ℕ} [NeZero n] (U : Config n) {z : Fin 4 → ℂ}

def rotate (p : Circular z) : WilsonFrame (Slot n) where
  T := changed U z
  gamma := (actualWilsonFrame U).gamma
  chir := (actualWilsonFrame U).chir
  shiftL μ := changedL p μ U
  shiftR μ := changedR p μ U
  gammaSA := (actualWilsonFrame U).gammaSA
  gammaSq := (actualWilsonFrame U).gammaSq
  cliff := (actualWilsonFrame U).cliff
  spins i j := (boundary_spin j (z j) (gammaSpin i)).mul_right
    (liftSpin_shift_commute (gammaSpin i) U j)
  chirSA := (actualWilsonFrame U).chirSA
  chirSq := (actualWilsonFrame U).chirSq
  graded := (actualWilsonFrame U).graded
  signs i := (boundary_spin i (z i) gradingSpin).mul_right
    (liftSpin_shift_commute gradingSpin U i)

theorem trivial : Circular (fun _ => 1) := by
  intro μ
  simp

theorem initial : (rotate U trivial).H = wilsonH U := by
  rw [← actual_H_literal U]
  have e : changed U (fun _ => 1) = shift U := by
    funext i
    rw [changed,boundary_one,one_mul]
  unfold rotate
  simp only [e]
  rfl

theorem product (z : Fin 4 → ℂ) {μ ν : Fin 4} (h : μ ≠ ν) :
    changed U z μ * changed U z ν =
    (boundary n (z μ) μ * boundary n (z ν) ν) * (shift U μ * shift U ν) := by
  rw [changed,changed,mul_assoc,← mul_assoc (shift U μ),
    (boundary_shift U h _).eq,mul_assoc,mul_assoc]

end IndexTransport

#print axioms IndexTransport.trivial
#print axioms IndexTransport.initial
#print axioms IndexTransport.product
