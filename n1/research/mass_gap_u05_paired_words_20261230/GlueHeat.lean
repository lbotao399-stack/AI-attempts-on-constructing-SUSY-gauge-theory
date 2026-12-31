import PairedWords.Reading

/-! The two endcaps stay on the right of every ordered word. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {J K : Type} [Fintype J] [Fintype K]
variable [NeZero n]

def middleHeat (a : Fin 4) (u : ℝ) (U V : Config n) : Carrier (Mode n a) :=
  exponential (signed (localDrift (restricted a ∅) u) (scatter edgeVector u)
    (fun _ => 1) U V) (enter a U * (enter a V)ᴴ)

def endRow (P : Poly n a J) (m : ℝ) (U : Config n) : Carrier (Mode n a) :=
  output P U * leave a m U

theorem heat_halves (hn : EvenBox n) (a : Fin 4) {u : ℝ} (hu : 0 ≤ u) (m : ℝ)
    (U V : Config n) :
    heat (physical hn a) (mixed ∅ (paste a U V)) u m (projectorAt occHalf) =
    both (leave a m U) (leave a m V) (middleHeat a u U V) := by
  have e : doubledSign (edgeSign (n := n) (a := a) ∅) = fun _ => 1 := by
    funext l
    simp [doubledSign,edgeSign,seamCoeff]
  rw [heat,adapted_action hn a ∅ U V,packed_Wilson hn a ∅ U V,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    initial_heat _ _ occHalf (start_action hn a),
    scatter_heat hu occHalf (restricted a ∅) edgeVector (edgeSign ∅) U V
      (restricted_trace hn a ∅ V) (restricted_star a ∅ V),e,
    paired_action _ _ (mass_action hn a) m]
  rfl

theorem glued (P : Poly n a J) (Q : Poly n a K) (hp : P.Inside) (hq : Q.Inside)
    (hn : EvenBox n) {u : ℝ} (hu : 0 ≤ u) (m : ℝ) (U V : Config n) :
    matrixValue P Q u m (paste a U V) =
      both (endRow Q m U) (endRow P m V) (middleHeat a u U V) occHalf occHalf := by
  rw [to_halves P Q hn]
  change (rear P (physical hn a) (paste a U V) * front Q (physical hn a) (paste a U V))
    (heat (physical hn a) (mixed ∅ (paste a U V)) u m (projectorAt occHalf))
      occHalf occHalf = _
  rw [pair_glue P Q hp hq hn,heat_halves hn a hu,combine]
  rfl

#print axioms PairedWords.middleHeat
#print axioms PairedWords.endRow
#print axioms PairedWords.heat_halves
#print axioms PairedWords.glued

end PairedWords
end
