import BoundaryWords.ReferenceDensity

/-! The sharp endpoint error is charged to a polynomial moment in the reference sea. The original gauge coupling, mass and denominator remain fixed. -/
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

def seaCost (β m : ℝ) (P : Config n → Obs n) :=
  ∫ U, seaDensity β m U * weighted m (P U) ∂linkMeasure n

theorem seaCost_pos (β m : ℝ) (P : Config n → Obs n) : 0 ≤ seaCost β m P :=
  integral_nonneg fun U => mul_nonneg (sea_pos _ _ U) (weighted_pos _ _)

theorem seaCost_int (g : P ∈ Good n) (β m : ℝ) :
    Integrable (fun U => seaDensity β m U * weighted m (P U)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((sea_cont n β m).mul (weighted_cont m g)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem seaCost_sup (he : Even n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (hw : ∀ U, weighted m (P U) ≤ B) (β : ℝ) :
    seaCost β m P ≤ ‖denominator (n:=n) β m‖ * B := by
  rw [← sea_integral he p b β,← integral_mul_const]
  exact integral_mono (seaCost_int g _ _) ((sea_integrable _ _ _).mul_const B)
    (fun U => mul_le_mul_of_nonneg_left (hw U) (sea_pos _ _ _))

theorem point_cost (hn : EvenBox n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ u) (hd : deep u d) (z : narrow n m u) (β β' : ℝ) :
    ‖linkRead β (nearby β β' u d P) - linkRead β (sharpValue P 0)‖ ≤
      seaCost β m P * (14 * pairError n m u) := by
  rw [linkRead,linkRead,seaCost,← integral_sub
    (show SummableLinks β (nearby β β' u d P) from summable_links (near_cont g β β' u d))
    (show SummableLinks β (sharpValue P 0) from
      LatticeDag.Compact.good_integrable β 0 g),← integral_mul_const]
  apply norm_integral_le_of_norm_le ((seaCost_int g β m).mul_const _)
  apply Eventually.of_forall
  intro U
  dsimp only
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative β U),seaDensity,mul_assoc,mul_assoc,
    ← mul_assoc ‖vacuum U m‖]
  exact mul_le_mul_of_nonneg_left (tilted_env hn h p b a hd z β' P)
    (gauge_density_nonnegative β U)

#print axioms BoundaryWords.seaCost
#print axioms BoundaryWords.seaCost_pos
#print axioms BoundaryWords.seaCost_int
#print axioms BoundaryWords.seaCost_sup
#print axioms BoundaryWords.point_cost

end BoundaryWords
end
