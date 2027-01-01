import ChargeLimit.GWBlocks

/-! The complete Wilson second variation decomposes into link-origin operators with fixed Fourier amplitudes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FlatGauge

open Matrix
open Infrared (z)
open FiniteDet (momentum coeff signal)
open Screening (Sites mesh)
open RealWave (R W G Q energy link corners)
variable {N : ℕ+} {i j a b m n p q : Fin 4} {c : Root}
  {k l x y : Lattice N} {h t : ℝ} {f g : Sites N}
variable {α : Lattice N → ℂ} {U : Mat (Lattice N) (Lattice N)}

lemma Pure.W_eq (hf : Pure f i t g) (c : Root) (a b : Fin 4) :
    block (W f i c t) a b = ∑ x : Lattice N, ∑ m, ∑ n, ∑ p, ∑ q,
      amplitude N a b m n p q • edge c g (origin x m n p) (origin x m n q) := by
  ext k l
  simp only [block,W,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [faces,← mul_div_assoc]
  simp only [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    hf.term c a b m n k l x

lemma Pure.test_R (hf : Pure f i t g) (c : Root) (a : Fin 4) (k l : Lattice N) :
    test (Uop (phase c g)) k l (block (R f i c t) a ()) =
      block (R f i c 0) a () k l := by
  rw [hf.R_eq,(pure_zero f i).R_eq]
  simp only [map_sum,map_smul,map_sub,test_edge,Matrix.sum_apply,Matrix.smul_apply,Matrix.sub_apply]

lemma Pure.test_W (hf : Pure f i t g) (c : Root) (a b : Fin 4) (k l : Lattice N) :
    test (Uop (phase c g)) k l (block (W f i c t) a b) =
      block (W f i c 0) a b k l := by
  rw [hf.W_eq,(pure_zero f i).W_eq]
  simp only [map_sum,map_smul,test_edge,Matrix.sum_apply,Matrix.smul_apply]

end ChargeLimit.VectorLoop.FlatGauge
