import ChargeLimit.Periodic.Cost

/-! The same finite logarithm for antiperiodic fermions with an explicit bound on both real phases and strict positivity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq)
variable {p : Plaq N} {x : Lattice N}
open BoxLaw (matterRatio)
open Thermal.Vacuum (curvature secant)
variable {T : Massless.Chart}

def matterCap (T : Massless.Chart) := 2 * (2/T.radius)^4
lemma matterCap_pos (T : Massless.Chart) : 0 < matterCap T := by
  have := T.pos
  unfold matterCap
  positivity

lemma allowed (i j : Fin 4) (s : Bool) (ht : |t| * (N.val:ℝ)^2 < T.radius) :
    ComplexLink.length (mode i j s N) * |t| < T.radius := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (HardStep.size i j s N) (abs_nonneg t)).trans_lt ht

lemma fermion_pos (i j : Fin 4) (ht : |t| * (N.val:ℝ)^2 < T.radius) :
    Secant.Positive N i j t := by
  have hp : ComplexLink.length (mode i j false N) * |0| < T.domain.radius := by
    simpa using T.domain.pos
  have hf := (T.domain.physical (opposite N) hp).1
  rw [(Tree.lifted _).cold] at hf
  exact ⟨hf,fun s => (T.domain.physical (opposite N) ((allowed i j s ht).trans_le T.le)).1⟩

lemma fermion_phase (i j : Fin 4) (s : Bool) (hz : t ≠ 0)
    (ht : |t| * (N.val:ℝ)^2 < T.radius) :
    |secant (Secant.path N i j s) t - curvature (opposite N) (Secant.path N i j s)| ≤
      (2/T.radius)^4 * t^2 * (N.val:ℝ)^8 := by
  have hh := HardStep.secant (i:=i) (f:=Secant.shape N j s) T (opposite N) hz (allowed i j s ht)
  have hd : 0 ≤ Forest.mass (mode i j s N) := by rw [← ComplexLink.length_sq]; positivity
  have he := pow_le_pow_left₀ hd (HardStep.mass_bound i j s N) 2
  rw [← pow_mul] at he
  exact hh.trans (mul_le_mul_of_nonneg_left he (by positivity))

end ChargeLimit.VectorLoop.WindowBound
