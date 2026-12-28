import XuGap.LocalPair
import XuGap.CenteredReading
import XuGap.MeasureSum

/-!
# A uniform shell estimate in the local algebra

Realize all hypotheses of the transfer sum for a local reading.
The two cutoffs, the wave spectrum, the dense pool and the real
charges refer to a single continuum sector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open Metric
variable {E r K : ℝ} (he : 0 < E) (hr : 0 < r) (l : OperatorLocality X.fields)
  (w : WardLocality X.fields) (A : LocalReading X.fields.susy X.fields.grade r K)

def ContinuumSector.measurement (h : EvenAt X.fields (closedBall 0 (2*r)) A.op) :
    MeasurementOrbit X.fields.grade X.energy he hr 24 K
      (S.moving (subtractMean (X.fields.vacuum:H) A.op) E r) where
  center := ⟪(X.fields.vacuum:H),A.op X.fields.vacuum⟫_ℂ
  localRead := X.readings hr A h l w
  realize x y := by
    rw [JointSpectrum.moving,S.transport_cut,subtractMean,map_sub,map_smul,
      S.transport_unit,compressed,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,
      S.nested le_rfl]
    rfl
  deriv := X.moving_null _ he hr

include l w in
theorem ContinuumSector.read_bound (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E r : ℝ}, 0 < E → 0 < r → r * E ≤ 1 →
      ∀ A : LocalReading X.fields.susy X.fields.grade r K,
        EvenAt X.fields (closedBall 0 (2*r)) A.op →
          ‖centeredOp (S.cut E) X.fields.vacuum A.op‖ ≤ C * (r*E) := by
  obtain ⟨C,hc,h⟩ := measurement_smoothed (B := singlePiece H) X.wardCore X.energy 24 hk
  refine ⟨C,hc,?_⟩
  intro E r he hr hu B hb
  let Y := subtractMean (X.fields.vacuum:H) B.op
  let b := X.prepare hr B.op l hb
  have ha : CenteredBand (X.translations.inUnits hr) b.orbit.point (S.moving Y E r) :=
    b.cut (S.cut_band E).hermitian (S.moving_regular Y he.le r)
      (fun x => S.transport_cut _ _ _)
  obtain ⟨ht⟩ := S.transfers Y he.le hr.le
  have hc' := h he hr hu _ _ _ ha ht (X.measurement he hr l w B hb)
  rw [JointSpectrum.moving,smul_zero,S.transport_zero] at hc'
  rw [← S.centered_cut]
  exact hc'

#print axioms XuGap.ContinuumSector.read_bound

end XuGap
