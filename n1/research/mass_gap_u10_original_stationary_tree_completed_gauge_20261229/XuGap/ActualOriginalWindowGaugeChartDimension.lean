import XuGap.ActualOriginalWindowGaugeChartInjective
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace XuGap
noncomputable section
open Matrix
variable {a m n r:Type} [Fintype a] [Fintype m] [Fintype n] [Fintype r]
/-- The relabeling between finite coordinate rosters in the common
Gaussian chart is a consequence of the actual physical tree-slice
chart bijection. It is not an extra geometric source assumption. -/
theorem actualWindowGaugeChartDimension
    (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (hVG:Function.Bijective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2)):
    Nonempty ((a⊕n)≃m⊕(n⊕r)):=by
  let L:(m→ℝ)×(r→ℝ)→ₗ[ℝ](a→ℝ):=V.mulVecLin.coprod G.mulVecLin
  have hL:Function.Bijective L:=hVG
  let E:=LinearEquiv.ofBijective L hL
  have hd:=E.finrank_eq
  have he:Fintype.card m+Fintype.card r=Fintype.card a:=by
    simpa [Module.finrank_prod] using hd
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_sum,←he]
  omega
#print axioms actualWindowGaugeChartDimension
end
end XuGap
