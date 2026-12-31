import BoundaryWords.RealDirection

/-! Only an upper bound for the signed real response and a bound on shifted pair readings are needed. -/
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
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}

def SurfaceTest (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ μ, PairBound D i μ (PairedWords.delta tr μ) ∧
    ∀ δ : ℝ, 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → ResponseAbove D i μ W

theorem SurfaceTest.boundary (h : SurfaceTest D) (p : NumberData D z) : BoundaryTest D := by
  filter_upwards [h] with i hi μ
  exact ⟨(hi μ).1,fun δ hd k W hw => ((hi μ).2 δ hd k W hw).test p hd hw⟩

theorem reflection_of_surface (p : NumberData D z) (v : Conventions D)
    (h : SurfaceTest D) : ReflectionPositiveO D :=
  reflection_of_boundary p v (h.boundary p)

#print axioms BoundaryWords.SurfaceTest
#print axioms BoundaryWords.SurfaceTest.boundary
#print axioms BoundaryWords.reflection_of_surface

end BoundaryWords
end
