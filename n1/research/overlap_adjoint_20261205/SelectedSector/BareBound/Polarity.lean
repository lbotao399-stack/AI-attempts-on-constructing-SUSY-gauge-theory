import BareBound.Square

/-! For the actual series, whenever it is summable its product with the Wilson prefactor squares to the identity. No spectral hypotheses are needed for this implication. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} (H : Op n)

theorem commute : Commute H (series H) := by
  have a : Commute H (slack H) :=
    (Commute.one_right H).sub_right (((Commute.refl H).pow_right 2).smul_right (1/256:ℂ))
  exact Commute.tsum_right H (fun k => (a.pow_right k).smul_right (signCoeff k:ℂ))

theorem scaled : ((1/16:ℂ) • H)^2 = 1 - slack H := by
  rw [slack,sub_sub_cancel,smul_pow]
  norm_num

theorem involution (a : Summable (terms H)) : polarity H * polarity H = 1 := by
  change ((1/16:ℂ) • H * series H) * ((1/16:ℂ) • H * series H) = 1
  rw [← sq,((commute H).smul_left (1/16:ℂ)).mul_pow,scaled,sq]
  exact inverse H a

theorem star_series (h : star H = H) : star (series H) = series H := by
  unfold series
  rw [tsum_star]
  refine tsum_congr (fun k => ?_)
  simp [terms,star_smul,star_pow,slack,h]

theorem self_adjoint (h : star H = H) : star (polarity H) = polarity H := by
  change star ((1/16:ℂ) • H * series H) = (1/16:ℂ) • H * series H
  rw [star_mul,star_series H h,star_smul,h]
  simp only [star_div₀,star_one,star_ofNat]
  exact ((commute H).smul_left _).eq.symm

end
end XuGap.BareBound
#print axioms XuGap.BareBound.commute
#print axioms XuGap.BareBound.scaled
#print axioms XuGap.BareBound.involution
#print axioms XuGap.BareBound.star_series
#print axioms XuGap.BareBound.self_adjoint
