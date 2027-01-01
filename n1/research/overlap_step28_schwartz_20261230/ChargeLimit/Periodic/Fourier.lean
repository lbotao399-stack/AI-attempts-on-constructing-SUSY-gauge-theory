import ChargeLimit.Periodic.Flat

/-! Unitary Fourier multiplication of an arbitrary bounded complex site function. -/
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

theorem product_norm (N : ℕ+) : ‖B N‖ * ‖F N‖ = 1 := by
  have he := congrArg norm (FlatGauge.bf N)
  rw [B,Matrix.smul_mul,norm_smul,l2_opNorm_conjTranspose_mul_self,norm_one] at he
  rw [B,norm_smul,l2_opNorm_conjTranspose,mul_assoc]
  exact he

lemma op_norm {f : Lattice N → ℂ} (hK : 0 ≤ K) (hf : ∀ x, ‖f x‖ ≤ K) :
    ‖Uop f‖ ≤ K := by
  have hk : ‖diagonal f‖ ≤ K := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hK).mpr hf
  rw [Uop]
  refine (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right
    ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_)
  rw [mul_right_comm,product_norm,one_mul]

lemma op_entry (f : Lattice N → ℂ) (k l : Lattice N) :
    Uop f k l = ∑ x, coeff k l x * f x := by
  rw [Uop,Matrix.mul_apply]
  simp only [B,mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    conjTranspose_apply,scale,F,of_apply,χ,coeff]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma carrier_norm (u : Space) (x : Lattice N) : ‖signal u x‖ = 1 := by
  have he := congrArg norm (FiniteDet.signal_unit u x)
  rw [norm_mul,norm_star,norm_one] at he
  nlinarith [norm_nonneg (signal u x)]

lemma link_norm (u : Space) (a : Fin 4) : ‖z 1 u a‖ = 1 := by
  have he := congrArg norm (Infrared.unitary 1 u a)
  rw [norm_mul,norm_star,norm_one] at he
  nlinarith [norm_nonneg (z 1 u a)]

end ChargeLimit.VectorLoop.WindowBound
