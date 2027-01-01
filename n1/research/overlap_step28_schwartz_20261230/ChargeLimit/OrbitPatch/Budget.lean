import ChargeLimit.OrbitPatch.Retain

/-! Haar integrals of gauge-invariant functions can be cut with this orbit density without overspending. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}

def Fixed (f : GaugeField N → ℝ) := ∀ g V, f (gaugeTransform g V) = f V

theorem insert (hf : Continuous f) (hi : Fixed f) (hk : Continuous k) :
    (∫ V, k V * f V ∂law (Edge N)) = ∫ V, mean k V * f V ∂law (Edge N) := by
  have h : Continuous (fun V => k V * f V) := hk.mul hf
  rw [← law_mean h]
  apply integral_congr_ae
  exact Eventually.of_forall fun V => by
    unfold mean
    simp only [show ∀ g V, f (gaugeTransform g V) = f V from hi,integral_mul_const]

theorem normalized (hf : Continuous f) (hi : Fixed f) (L : ℝ) :
    (∫ V, density L V * f V ∂law (Edge N)) = ∫ V, f V ∂law (Edge N) := by
  rw [insert hf hi (density_cont ..)]
  simp only [unit,one_mul]

theorem bound (hf : Continuous f) (hi : Fixed f) (hp : ∀ V, 0 ≤ f V) (L R : ℝ) :
    (∫ V, clip L R V * f V ∂law (Edge N)) ≤ ∫ V, f V ∂law (Edge N) := by
  have ha : Continuous (fun V => clip L R V * f V) := (clip_cont ..).mul hf
  have hb : Continuous (fun V => density L V * f V) := (density_cont ..).mul hf
  refine le_trans ?_ (normalized hf hi L).le
  exact integral_mono
    (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun V => mul_le_mul_of_nonneg_right (clip_le ..) (hp V)

end ChargeLimit.OrbitPatch
