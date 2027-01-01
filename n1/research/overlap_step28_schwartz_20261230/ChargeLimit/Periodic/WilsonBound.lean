import ChargeLimit.Periodic.FaceOperator

/-! A uniform bound on the full Wilson Hessian throughout a fixed complex disk. -/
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
namespace Probe
variable (p : Probe)

lemma four {E : Type} [NormedAddCommGroup E] {f : Fin 4 → E}
    (h : ∀ i, ‖f i‖ ≤ K) : ‖∑ i, f i‖ ≤ 4*K := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

lemma face_norm (ht : ‖t‖ ≤ 1) (a b : Pol) :
    ‖block (p.W t) a b‖ ≤ 128 * faceConstant := by
  rw [block_W,norm_smul,norm_inv,Complex.norm_ofNat]
  have hx := four fun d => four fun e => four fun g => four fun k => p.piece_norm ht a b d e g k
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq (by ring)

def wilsonCap := 2048 * faceConstant

lemma wilsonCap_pos : 0 < wilsonCap := mul_pos (by norm_num) face_positive

theorem W_bound (ht : ‖t‖ ≤ 1) : ‖p.W t‖ ≤ wilsonCap :=
  (blocks_bound (p.face_norm ht)).trans_eq (by simp [Pol,wilsonCap]; ring)

end Probe

end ChargeLimit.VectorLoop.WindowBound
