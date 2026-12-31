import BoundaryWords.ReferenceIntegral

/-! For the empty polynomial the new integrated size is exactly the positive-mass denominator. -/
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
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}

omit [NeZero n] in
theorem weighted_one (n : ℕ) (m : ℝ) : weighted m (1:Obs n) = 1 := by
  have e : coeffs (1:Obs n) = Finsupp.single 1 1 := by
    rw [coeffs,map_one]
    rfl
  simp [weighted,e,Finsupp.support_single_ne_zero,FreeMonoid.toList_one]

theorem seaCost_one (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    seaCost β m (1 : Config n → Obs n) = ‖denominator (n:=n) β m‖ := by
  simp only [seaCost,Pi.one_apply,weighted_one,mul_one]
  exact sea_integral he p b β

#print axioms BoundaryWords.weighted_one
#print axioms BoundaryWords.seaCost_one

end BoundaryWords
end
