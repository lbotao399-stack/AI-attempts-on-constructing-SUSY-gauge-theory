import XuGap.ActualProductWardLocality
noncomputable section
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H} (Q F G U V : Module.End ℂ D)

theorem actualCenteredOddDiff (a : ℂ) :
    oddDiff Q (F*G-a • 1)=oddDiff Q (F*G) := by
  unfold oddDiff
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  abel

theorem actualCenteredOddDiff_product_remote (p : Bool) (a b c d : ℂ) (hc : c*c=1) (hd : d*d=1)
    (hF : F*U=c • (U*F)) (hF' : F*V=c • (V*F))
    (hG : G*U=c • (U*G)) (hG' : G*V=c • (V*G))
    (hQF : gradedDiff Q F p*U=d • (U*gradedDiff Q F p))
    (hQF' : gradedDiff Q F p*V=d • (V*gradedDiff Q F p))
    (hQG : gradedDiff Q G p*U=d • (U*gradedDiff Q G p))
    (hQG' : gradedDiff Q G p*V=d • (V*gradedDiff Q G p)) :
    Commute (oddDiff Q (F*G-a • 1)) (U*V-b • 1) := by
  rw [actualCenteredOddDiff Q F G a]
  apply Commute.sub_right
  · exact actualOddDiff_product_remote Q F G U V p c d hc hd hF hF' hG hG' hQF hQF' hQG hQG'
  · exact (Commute.one_right _).smul_right b

#print axioms XuGap.actualCenteredOddDiff
#print axioms XuGap.actualCenteredOddDiff_product_remote
end XuGap