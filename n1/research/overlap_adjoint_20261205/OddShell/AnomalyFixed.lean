import OddShell.AnomalyDifference
import D4Bridge.StationaryZero
import D4Bridge.SlotMeasurements

/-! Compact tests and the fixed vacuum remove the constant ambiguity in both anomaly fields. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} (R : PointLorentz C B)
    (P : PointParity R) (det : slotDetection C)

include P det in
theorem fixed_from_stationary {v : V}
    (h : ∀ f, F.smear f true v = 0) (g : Λ)
    (d : ∀ i j, F.deriv i j (R.act g v - v) = 0) : R.act g v = v := by
  have sign : P.sign v = v := by
    apply F.detects
    intro f p
    cases p <;> simp [P.test,h]
  have e : C.HasParity false (R.act g v - v) := by
    apply P.even
    rw [map_sub,← P.rotate,sign]
  apply sub_eq_zero.mp
  apply stationary_zero det e d
  have eq : Z.action.transform g Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (Z.fixed g)
  have k := R.field g v Z.fields.vacuum Z.fields.vacuum
  rw [eq] at k
  exact (map_sub (C.formAt _ _) _ _).trans (sub_eq_zero.mpr k.symm)

include P det in
theorem fixed_anomaly_pair (g : Λ) :
    R.act g F.X = F.X ∧ R.act g F.Xstar = F.Xstar := by
  exact ⟨fixed_from_stationary R P det F.anomaly_parity g
      (fun i j => (anomaly_stationary_pair R g i j).1),
    fixed_from_stationary R P det (fun f => by rw [F.hStar]; rfl) g
      (fun i j => (anomaly_stationary_pair R g i j).2)⟩

#print axioms XuGap.NativeSchwartz.fixed_from_stationary
#print axioms XuGap.NativeSchwartz.fixed_anomaly_pair
end XuGap.NativeSchwartz
