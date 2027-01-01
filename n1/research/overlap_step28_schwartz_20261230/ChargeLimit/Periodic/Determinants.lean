import ChargeLimit.Periodic.Radius

/-! Uniform zero-free disks and exponential determinant bounds for the full finite matrices before taking logarithms. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
namespace Probe
variable (p : Probe)

def radius (m K : ℝ) := (price m K * p.length)⁻¹

lemma radius_pos (m K : ℝ) : 0 < p.radius m K :=
  inv_pos.mpr (mul_pos (price_pos m K) p.pos)

lemma transfer_G (hm : 0 < m) (K : ℝ) :
    SafeDisk (relative (p.G (p.mass m))) (p.radius m K) (p.length^4) ∧
      ∀ z ∈ ball (0:ℂ) (p.radius m K), (p.G (p.mass m) z).det ≠ 0 := by
  have he := normalized (F:=p.G (p.mass m)) (p.radius_pos m K)
    (p.start_scalar (p.mass_pos hm)) (fun z _ => (p.ghost _ z).det.differentiableWithinAt)
    (fun _ ht => p.ghost_change hm ht)
  simpa [length,Paper.Lattice,Sc,Fintype.card_fun] using he

lemma transfer_Q (hm : 0 < m) (hw : Bound p.length K (p.H (p.mass m))) :
    SafeDisk (relative (p.Q (p.mass m))) (p.radius m K) (4*p.length^4) ∧
      ∀ z ∈ ball (0:ℂ) (p.radius m K), (p.Q (p.mass m) z).det ≠ 0 := by
  have hv := p.start_vector (p.mass_pos hm)
  rw [Matrix.mul_assoc] at hv
  have he := normalized (F:=p.Q (p.mass m)) (p.radius_pos m K) hv
    (fun z hz => (p.vector (p.regular_G hm
      (p.size_control (le_max_left _ _) hz))).det.differentiableWithinAt)
    (fun _ ht => p.vector_change hm hw ht)
  simpa [length,Paper.Lattice,Pol,Fintype.card_fun,mul_comm] using he

end Probe

end ChargeLimit.VectorLoop.WindowBound
