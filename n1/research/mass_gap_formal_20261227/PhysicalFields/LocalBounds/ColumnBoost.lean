import LocalBounds.TestColumns
import LocalBounds.TimelikeRegion

/-!
Pass the timelike projection through the actual strongly continuous
vacuum integral.  No continuity of the operator-valued representation
in operator norm is used.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {g : Generators m} {K : Set Four} {d : ℝ}

theorem Compose.column_integrable (m : Motion s) {k : Momentum → ℂ} (hk : Integrable k)
    (v : H) : Integrable (fun x => k x • m.U (coordinates ((2 * Real.pi) • x)) v) := by
  have hc : Continuous (fun x => m.U (coordinates ((2 * Real.pi) • x)) v) :=
    (m.strong v).comp (coordinates.continuous.comp (continuous_const.smul continuous_id))
  refine (hk.norm.mul_const ‖v‖).mono' (hk.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul,m.unit_norm]

theorem Compose.column_boost (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) {L e : ℝ} (hL : 0 < L) (he : 0 < e)
    {k : Momentum → ℂ} (hk : Integrable k) (c : ℂ) (v : H) :
    physicalProj m Spectral.timelike
      (columnTest m k (c • s.P (L*e) (B.V Timelike.north (1/e) v))) =
    c • ∫ x, k x • boostOrbit B e ((2*Real.pi) • x) (S.proj (timelikeRegion L e) v) := by
  unfold columnTest
  rw [← (physicalProj m Spectral.timelike).integral_comp_comm (column_integrable m hk _),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  have comm (a : Spacetime) (w : H) :
      m.U a (s.P (L*e) w) = s.P (L*e) (m.U a w) :=
    DFunLike.congr_fun (ambient_reduce m (mul_pos hL he).le a).symm.eq w
  rw [map_smul (m.U _),smul_comm (k x) c,map_smul,map_smul,comm]
  exact congrArg (fun u => c • k x • u)
    (boost_orbit_project g B action hL he v ((2*Real.pi) • x))

theorem Compose.normal_column_boost (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) {e : ℝ} (he : 0 < e)
    {k : Momentum → ℂ} (hk : Integrable k) (c : ℂ) (v : H) :
    physicalProj m Spectral.timelike
      (columnTest m k (c • s.P e (B.V Timelike.north (1/e) v))) =
    c • ∫ x, k x • boostOrbit B e ((2*Real.pi) • x) (S.proj (timelikeRegion 1 e) v) := by
  simpa only [one_mul] using column_boost g B action one_pos he hk c v

#print axioms XuGap.Compose.column_integrable
#print axioms XuGap.Compose.column_boost
#print axioms XuGap.Compose.normal_column_boost
end XuGap
