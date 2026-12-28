import XuGap.NativePairSiteGramForm947
import XuGap.NativePairScalarGram947
namespace XuGap.NativePairSiteGram947
noncomputable section
open scoped Matrix InnerProductSpace BigOperators
open XuGap.NativePairScalarGram947
open XuGap.ActualNativeQColor XuGap.ActualNativeColorReality

theorem siteGram_trace_re (u v:SC):
    (Matrix.trace (siteGram u v)).re/2=‖u‖^2+‖v‖^2:=by
  rw [siteGram_form]
  exact gram4_trace_re (‖u‖^2) (‖v‖^2) ⟪u,v⟫_ℂ ⟪u,colorJ v⟫_ℂ

theorem sitePairB_inner (u v u' v':SC):
    ⟪sitePairB u v,sitePairB u' v'⟫_ℂ =
      star ⟪u,v⟫_ℂ*⟪u',v'⟫_ℂ+star ⟪u,colorJ v⟫_ℂ*⟪u',colorJ v'⟫_ℂ:=by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change ⟪⟪u,v⟫_ℂ,⟪u',v'⟫_ℂ⟫_ℂ+
    ⟪⟪u,colorJ v⟫_ℂ,⟪u',colorJ v'⟫_ℂ⟫_ℂ=_
  simp only [RCLike.inner_apply',starRingEnd_apply]

theorem siteGram_product_trace_re (u v u' v':SC):
    (Matrix.trace (siteGram u v*siteGram u' v')).re/2=
      ‖u‖^2*‖u'‖^2+‖v‖^2*‖v'‖^2+2*(⟪sitePairB u v,sitePairB u' v'⟫_ℂ).re:=by
  rw [siteGram_form u v,siteGram_form u' v',sitePairB_inner]
  exact gram4_product_trace_re (‖u‖^2) (‖v‖^2) (‖u'‖^2) (‖v'‖^2)
    ⟪u,v⟫_ℂ ⟪u,colorJ v⟫_ℂ ⟪u',v'⟫_ℂ ⟪u',colorJ v'⟫_ℂ

end
end XuGap.NativePairSiteGram947
#print axioms XuGap.NativePairSiteGram947.siteGram_trace_re
#print axioms XuGap.NativePairSiteGram947.sitePairB_inner
#print axioms XuGap.NativePairSiteGram947.siteGram_product_trace_re
