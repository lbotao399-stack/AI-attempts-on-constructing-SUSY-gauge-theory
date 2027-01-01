import Mathlib.Tactic

/-! Exact scalar Young budget used in the original actual positive
C3 complement completion. Here x and y are the two orthogonal
physical three-form component lengths, m is the actual lower
on ker d3, K the actual full uncompleted matrix norm, δ the
actual nonzero d3 singular-value floor in the away-from-harmonic
region. This supplies the numeric gamma choice only, not the
source-specific range, harmonic continuity, or matrix input. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualHistC3GammaYoung432
    (m K δ γ x y:ℝ)(hm:0<m)
    (hGamma:K+2*K^2/m+m/2≤γ*δ^2):
    m/2*(x^2+y^2) ≤ m*x^2-2*K*x*y-K*y^2+γ*δ^2*y^2:=by
  have hY:0≤(m*x-2*K*y)^2/(2*m):=div_nonneg (sq_nonneg _) (by positivity)
  have he:(m*x-2*K*y)^2/(2*m)=m/2*x^2-2*K*x*y+2*K^2/m*y^2:=by
    field_simp [hm.ne'] <;> ring
  rw [he] at hY
  have hG:=mul_le_mul_of_nonneg_right hGamma (sq_nonneg y)
  linarith

/-- The explicit actual source gamma choice meets precisely the
needed scalar budget, provided the genuine δ is positive. -/
theorem actualHistC3GammaChoice432 (m K δ:ℝ)(hm:0<m)(hδ:0<δ):
    let γ:ℝ:=(K+2*K^2/m+m)/δ^2
    K+2*K^2/m+m/2≤γ*δ^2:=by
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')]
  linarith

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3GammaYoung432
#print axioms Step17Source.Occupied.HardTwo.actualHistC3GammaChoice432
