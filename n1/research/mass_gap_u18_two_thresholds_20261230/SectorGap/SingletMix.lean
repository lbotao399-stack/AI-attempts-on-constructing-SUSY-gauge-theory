import SectorGap.SingletOrder

/-! # Exact mixing of the square with the two bilinears -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
namespace SectorGap.LocalOrder.Square

variable {n : ℕ} (x : Site n)

def S := ∑ a, J x a
def T := ∑ a, K x a
def lower := (5 : ℂ) • S x + T x

variable [NeZero n]

theorem contraction : order (S x) = S x + (3 : ℂ) • (1 : Obs n) := by
  simp only [S,map_add,first,Fin.sum_univ_three]
  simp only [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  abel

theorem opposite : order (T x) = T x - (3 : ℂ) • (1 : Obs n) := by
  simp only [T,map_add,second,Fin.sum_univ_three]
  simp only [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  abel

theorem insertion : order (lower x) = lower x + (12 : ℂ) • (1 : Obs n) := by
  rw [lower,map_add,map_smul,contraction,opposite]
  module

set_option maxHeartbeats 600000 in
theorem square :
    order (S x * S x) = S x * S x + lower x + (6 : ℂ) • (1 : Obs n) := by
  simp only [lower,S,T,add_mul,mul_add,map_add,Fin.sum_univ_three,double,
    separate x 0 1 (by decide), separate x 0 2 (by decide),
    separate x 1 0 (by decide), separate x 1 2 (by decide),
    separate x 2 0 (by decide), separate x 2 1 (by decide)]
  simp only [show (5 : ℂ) = 1 + 1 + 1 + 1 + 1 by norm_num,
    show (6 : ℂ) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num,add_smul,one_smul]
  abel

theorem cancel :
    order (S x * S x - lower x) = S x * S x - (6 : ℂ) • (1 : Obs n) := by
  rw [map_sub,square,insertion]
  module

end SectorGap.LocalOrder.Square

#print axioms SectorGap.LocalOrder.Square.contraction
#print axioms SectorGap.LocalOrder.Square.opposite
#print axioms SectorGap.LocalOrder.Square.insertion
#print axioms SectorGap.LocalOrder.Square.square
#print axioms SectorGap.LocalOrder.Square.cancel
