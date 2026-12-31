import BoundaryWords.Stage

/-! Normalization by the common positive vacuum preserves reality of each quadratic direction on the path. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {I : Type} [Fintype I] {X : I → Config n → Obs n} {Y : I → I → Config n → Obs n}
variable {b : Bool}

def pathMean (a : Fin 4) (β u : ℝ) (d : ℕ) (s : ℝ)
    (Y : I → I → Config n → Obs n) (i j : I) :=
  pathMatrix a β u d s Y i j / moment β (surface a u d) (nearVac n β β u d) s

theorem quadratic_div (c : I → ℂ) (M : I → I → ℂ) (z : ℂ) :
    quadratic c (fun i j => M i j / z) = quadratic c M / z := by
  simp only [quadratic,Finset.sum_div,mul_div_assoc]

theorem quadratic_difference (c : I → ℂ) (M T : I → I → ℂ) :
    quadratic c (fun i j => M i j - T i j) = quadratic c M - quadratic c T := by
  simp only [quadratic,mul_sub,Finset.sum_sub_distrib]

theorem path_mean_real (hn : EvenBox n) (p : ∀ i, Physical a (X i)) (h : witnessed a u b X Y)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (d : ℕ) (s : ℝ) (c : I → ℂ) :
    (quadratic c (pathMean a β u d s Y)).im = 0 := by
  obtain ⟨z,_,e⟩ := path_pos hn a β u d s
  unfold pathMean
  rw [quadratic_div,e,Complex.div_im,path_real hn p h hb hu,Complex.ofReal_im]
  ring

#print axioms BoundaryWords.pathMean
#print axioms BoundaryWords.quadratic_div
#print axioms BoundaryWords.quadratic_difference
#print axioms BoundaryWords.path_mean_real

end BoundaryWords
end
