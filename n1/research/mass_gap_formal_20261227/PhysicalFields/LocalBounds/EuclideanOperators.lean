import LocalBounds.EuclideanZoom
/-! Operations on sequences of pulled-back test functions. A
derivative costs the inverse radius and a coordinate contributes
one radius. Their commutator is independent of scale. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

abbrev Compose.euSequence := ℕ → euTest

def Compose.euDiff (i : euIndex) : Module.End ℂ euSequence where
  toFun f n := (euRadius n:ℂ)⁻¹ • euPartial i (f n)
  map_add' f g := by funext n; simp [smul_add]
  map_smul' c f := by funext n; simp [smul_comm (euRadius n:ℂ)⁻¹ c]

def Compose.euTimes (i : euIndex) : Module.End ℂ euSequence where
  toFun f n := (euRadius n:ℂ) • (euCoordinate i * f n)
  map_add' f g := by funext n; simp [mul_add,smul_add]
  map_smul' c f := by funext n; simp [mul_smul_comm,smul_comm (euRadius n:ℂ) c]

theorem Compose.eu_diff_value (i : euIndex) (f : euSequence) (n : ℕ) :
    euDiff i f n = (euRadius n:ℂ)⁻¹ • euPartial i (f n) := rfl

theorem Compose.eu_times_value (i : euIndex) (f : euSequence) (n : ℕ) :
    euTimes i f n = (euRadius n:ℂ) • (euCoordinate i * f n) := rfl

theorem Compose.eu_scaled_diff (i : euIndex) (f : euSequence) (n : ℕ) :
    euZoom n (euDiff i f n) = euPartial i (euZoom n (f n)) := by
  rw [eu_diff_value,map_smul,eu_zoom_partial]

theorem Compose.eu_scaled_times (i : euIndex) (f : euSequence) (n : ℕ) :
    euZoom n (euTimes i f n) = euCoordinate i * euZoom n (f n) := by
  rw [eu_times_value,map_smul,eu_zoom_multiply]

theorem Compose.eu_diff_commute (i j : euIndex) (f : euSequence) :
    euDiff i (euDiff j f) = euDiff j (euDiff i f) := by
  funext n
  simp only [eu_diff_value,map_smul,eu_partial_commute i j]

theorem Compose.eu_diff_times (i j : euIndex) (f : euSequence) :
    euDiff i (euTimes j f) = euTimes j (euDiff i f) + if i = j then f else 0 := by
  funext n
  rw [eu_diff_value,eu_times_value,map_smul,inv_smul_smul₀ (eu_scale_ne n),
    eu_partial_multiply,Pi.add_apply,eu_times_value,eu_diff_value,mul_smul_comm,
    smul_inv_smul₀ (eu_scale_ne n)]
  split <;> rfl

def Compose.euSeed (k : ℕ) (g : euTest) : euSequence :=
  fun n => ((euRadius n:ℂ)^k * (euRadius n:ℂ)⁻¹) • g

theorem Compose.eu_times_seed (i : euIndex) (k : ℕ) (g : euTest) :
    euTimes i (euSeed k g) = euSeed (k+1) (euCoordinate i * g) := by
  funext n
  simp only [eu_times_value,euSeed,mul_smul_comm,smul_smul,pow_succ',mul_assoc]

theorem Compose.eu_diff_seed (i : euIndex) (n : ℕ) :
    euZoom n (euSeed 0 (euPartial i euCutoff) n) = euPartial i (euZoom n euCutoff) := by
  simp [euSeed,eu_zoom_partial]

#print axioms XuGap.Compose.eu_diff_value
#print axioms XuGap.Compose.eu_times_value
#print axioms XuGap.Compose.eu_scaled_diff
#print axioms XuGap.Compose.eu_scaled_times
#print axioms XuGap.Compose.eu_diff_commute
#print axioms XuGap.Compose.eu_diff_times
#print axioms XuGap.Compose.eu_times_seed
#print axioms XuGap.Compose.eu_diff_seed
end XuGap
