import ChargeLimit.Periodic.Multiplier

/-! The two complex Fourier amplitudes, and the uniform multiplier estimate they induce at every site. -/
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
open FlatGauge (block Uop F B scale χ)
open FiniteDet (coeff signal)
variable {a₁ a₂ b₁ b₂ d e g k : Fin 4} {α β γ δ X Y U V Z : ℂ}

lemma mul_small (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ K) : ‖α*β‖ ≤ K :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hα).trans hβ)

lemma multiplier_bound (c : Root) (i : Fin 4) (w : Space) (d e g k : Fin 4)
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ‖multiplier (charge c) i 1 w d e g k α β‖ ≤ faceConstant := by
  apply factor_bound
  · exact ((norm_add_le _ _).trans (add_le_add (mul_small hα (turn_norm w i d e g k))
      (mul_small hβ (turn_norm (-w) i d e g k)))).trans_eq (by norm_num)
  exact ((norm_add_le _ _).trans (add_le_add (mul_small hα (transport_norm_le w i d e 3))
    (mul_small hβ (transport_norm_le (-w) i d e 3)))).trans_eq (by norm_num)

namespace Probe
variable (p : Probe)

def freq := FiniteDet.wave p.N p.j 1
def posMode (t : ℂ) (x : Lattice p.N) := (p.line t).2 * signal p.freq x
def negMode (t : ℂ) (x : Lattice p.N) := (p.line t).1 * signal (-p.freq) x

lemma mode_norm (ht : ‖t‖ ≤ 1) (x : Lattice p.N) :
    ‖p.posMode t x‖ ≤ 1 ∧ ‖p.negMode t x‖ ≤ 1 := by
  simp only [posMode,negMode,norm_mul,carrier_norm,mul_one]
  exact ⟨mul_small ht (direction_small p.s).2,mul_small ht (direction_small p.s).1⟩

def coeffAt (t : ℂ) (d e g k : Fin 4) (x : Lattice p.N) :=
  multiplier (charge p.c) p.i 1 p.freq d e g k (p.posMode t x) (p.negMode t x)

lemma coeff_norm (ht : ‖t‖ ≤ 1) (d e g k : Fin 4) :
    ‖Uop (p.coeffAt t d e g k)‖ ≤ faceConstant :=
  op_norm face_positive.le fun x => multiplier_bound _ _ _ _ _ _ _ (p.mode_norm ht x).1
    (p.mode_norm ht x).2

end Probe

end ChargeLimit.VectorLoop.WindowBound
