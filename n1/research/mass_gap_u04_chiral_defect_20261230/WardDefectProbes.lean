import XuGap.WardDefectClosed

/-!
# Realize the scalar gate on the actual continuous determinant trace

A single adjusted radius implements each shift. This construction
retains the full multiplicity of ties at the closed threshold.
-/

noncomputable section
open XuGap.WardGram
open scoped BigOperators
namespace XuGap.WardDefect

def radius (h c : ℝ) (p : ℕ) := h * c ^ ((↑(2*p:ℕ):ℝ)⁻¹)

theorem radius_pos {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (p : ℕ) : 0 < radius h c p :=
  mul_pos hh (Real.rpow_pos_of_pos hc _)

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem realize {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {p : ℕ} (hp : 0 < p) (i : I) :
    probe (levels A i / h^2) c p = fraction A p (radius h c p) i := by
  rw [probe,fraction,band,radius,mul_pow,
    Real.rpow_inv_natCast_pow hc.le (by positivity),div_pow,← pow_mul]
  have he : h^(2*p) ≠ 0 := (pow_pos hh _).ne'
  rw [← mul_div_mul_left c _ he,mul_add,mul_div_cancel₀ _ he]

def scanner (h : ℝ) (p : ℕ) :=
  3 * count A (p+1) (radius h 2 (p+1)) - 2 * count A (p+1) (radius h 1 (p+1))

theorem scanner_sum {h : ℝ} (hh : 0 < h) (p : ℕ) :
    scanner A h p = ∑ i, gate (levels A i/h^2) (p+1) := by
  simp only [scanner,count,Finset.mul_sum,← Finset.sum_sub_distrib,gate,
    realize _ hh (show (0:ℝ)<2 by norm_num) (Nat.succ_pos p),
    realize _ hh zero_lt_one (Nat.succ_pos p)]

theorem scanner_continuous {X : Type*} [TopologicalSpace X] {B : X → Matrix I I ℂ}
    (hB : Continuous B) {h : ℝ} (hh : 0 < h) (p : ℕ) :
    Continuous (fun x => scanner (B x) h p) :=
  (continuous_const.mul (count_continuous hB _ (radius_pos hh (by norm_num) _))).sub
    (continuous_const.mul (count_continuous hB _ (radius_pos hh zero_lt_one _)))

#print axioms XuGap.WardDefect.radius
#print axioms XuGap.WardDefect.radius_pos
#print axioms XuGap.WardDefect.realize
#print axioms XuGap.WardDefect.scanner
#print axioms XuGap.WardDefect.scanner_sum
#print axioms XuGap.WardDefect.scanner_continuous

end XuGap.WardDefect
