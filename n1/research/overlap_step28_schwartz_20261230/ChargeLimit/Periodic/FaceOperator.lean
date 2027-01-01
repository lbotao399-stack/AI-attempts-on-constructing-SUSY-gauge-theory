import ChargeLimit.Periodic.Profile

/-! The full Wilson face is a sum of products of bounded Fourier multipliers and diagonal leg phases. -/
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

def legs (N : ℕ+) (a d e k : Fin 4) : Mat (Lattice N) (Lattice N) :=
  diagonal fun x => leg 1 (momentum x) a d e k

def piece (t : ℂ) (a b d e g k : Fin 4) :=
  (legs p.N a d e g)ᴴ * Uop (p.coeffAt t d e g k) * legs p.N b d e k

lemma legs_norm (N : ℕ+) (a d e k : Fin 4) : ‖legs N a d e k‖ ≤ 1 := by
  rw [legs,l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => leg_norm _ _ _ _ _

lemma piece_norm (ht : ‖t‖ ≤ 1) (a b d e g k : Fin 4) :
    ‖p.piece t a b d e g k‖ ≤ faceConstant := by
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (legs_norm _ _ _ _ _)).trans ?_)
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) (legs_norm _ _ _ _ _)).trans
    (p.coeff_norm ht _ _ _ _)

lemma piece_entry (t : ℂ) (a b d e g k : Fin 4) (u v : Lattice p.N) :
    p.piece t a b d e g k u v =
    ∑ x, coeff u v x * (star (leg 1 (momentum u) a d e g) *
      leg 1 (momentum v) b d e k * p.coeffAt t d e g k x) := by
  rw [piece,legs,legs,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
    Pi.star_apply,op_entry,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem block_W (t : ℂ) (a b : Fin 4) :
    block (p.W t) a b =
      (2:ℂ)⁻¹ • ∑ d, ∑ e, ∑ g, ∑ k, p.piece t a b d e g k := by
  ext u v
  simp only [block,W,RealWave.wilsonOp,RealWave.extend,Matrix.of_apply,FiniteDet.wilsonPiece,
    entry_eq,entry,faces,kernel,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,piece_entry]
  simp only [div_eq_inv_mul,← mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  unfold coeffAt posMode negMode freq
  ring

end Probe

end ChargeLimit.VectorLoop.WindowBound
