import BoundaryWords.FaceError
import ThermalWords.Scaling

/-! Test the whole finite word matrix against one complex direction before estimating any insertion. -/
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
variable {A : Fin k → Fin k → Config n → Obs n} {c : Fin k → ℂ}
variable {F : (Config n → ℝ) → ℝ} {L : Config n → ℝ} {ι : Type}

def impact (a : Fin 4) (β u : ℝ) (d : ℕ) (A : Fin k → Fin k → Config n → Obs n)
    (c : Fin k → ℂ) (L : Config n → ℝ) : ℝ :=
  (quadratic c (fun x y => connected β (surface a u d)
    (nearby β β u d (A x y)) (nearVac n β β u d) L)).re

structure LinearProbe (F : (Config n → ℝ) → ℝ) : Prop where
  sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Config n → ℝ), (∀ i ∈ s, Continuous (f i)) →
    F (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, F (f i)
  scale : ∀ (r : ℝ) (L : Config n → ℝ), F (fun U => r * L U) = r * F L
  const : ∀ r : ℝ, F (fun _ => r) = 0
  shift : ∀ {L : Config n → ℝ}, Continuous L → ∀ r : ℝ, F (fun U => L U + r) = F L

theorem quadratic_sum (c : Fin k → ℂ) (s : Finset ι) (B : ι → Fin k → Fin k → ℂ) :
    (quadratic c (fun x y => ∑ i ∈ s, B i x y)).re =
      ∑ i ∈ s, (quadratic c (B i)).re := by
  simp only [quadratic,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm (s:=s)]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem quadratic_real_scale (c : Fin k → ℂ) (M : Fin k → Fin k → ℂ) (r : ℝ) :
    (quadratic c (fun x y => (r:ℂ) * M x y)).re = r * (quadratic c M).re := by
  rw [show quadratic c (fun x y => (r:ℂ) * M x y) = (r:ℂ) * quadratic c M from by
    simp only [quadratic,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _]
  simp

#print axioms BoundaryWords.impact
#print axioms BoundaryWords.LinearProbe
#print axioms BoundaryWords.quadratic_sum
#print axioms BoundaryWords.quadratic_real_scale

end BoundaryWords
end
