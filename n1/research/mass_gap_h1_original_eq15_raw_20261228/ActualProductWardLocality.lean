import XuGap.TwistedJacobi

noncomputable section
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H} (Q F G U V : Module.End ℂ D)

theorem actualOddDiff_product (p : Bool) :
    oddDiff Q (F*G) = gradedDiff Q F p * G + (if p then -1 else 1 : ℂ) • (F*gradedDiff Q G p) := by
  cases p
  · change Q*(F*G)-(F*G)*Q=(Q*F-F*Q)*G+(1:ℂ) • (F*(Q*G-G*Q))
    rw [one_smul]
    simp only [sub_mul,mul_sub,mul_assoc]
    abel
  · change Q*(F*G)-(F*G)*Q=(Q*F+F*Q)*G+(-1:ℂ) • (F*(Q*G+G*Q))
    calc
      _ = (Q*F+F*Q)*G-F*(Q*G+G*Q) := by
        simp only [add_mul,mul_add,mul_assoc]
        abel
      _ = _ := by
        rw [sub_eq_add_neg]
        congr 1
        exact (neg_one_smul ℂ _).symm

theorem actualFactorCommutesEven (c : ℂ) (hc : c*c=1)
    (hU : F*U=c • (U*F)) (hV : F*V=c • (V*F)) :
    Commute F (U*V) := by
  change F*(U*V)=(U*V)*F
  rw [← mul_assoc,hU,smul_mul_assoc,mul_assoc,hV,mul_smul_comm,smul_smul,hc,one_smul,← mul_assoc]

theorem actualOddDiff_product_remote (p : Bool) (c d : ℂ) (hc : c*c=1) (hd : d*d=1)
    (hF : F*U=c • (U*F)) (hF' : F*V=c • (V*F))
    (hG : G*U=c • (U*G)) (hG' : G*V=c • (V*G))
    (hQF : gradedDiff Q F p*U=d • (U*gradedDiff Q F p))
    (hQF' : gradedDiff Q F p*V=d • (V*gradedDiff Q F p))
    (hQG : gradedDiff Q G p*U=d • (U*gradedDiff Q G p))
    (hQG' : gradedDiff Q G p*V=d • (V*gradedDiff Q G p)) :
    Commute (oddDiff Q (F*G)) (U*V) := by
  rw [actualOddDiff_product Q F G p]
  apply Commute.add_left
  · exact (actualFactorCommutesEven (gradedDiff Q F p) U V d hd hQF hQF').mul_left
      (actualFactorCommutesEven G U V c hc hG hG')
  · exact (((actualFactorCommutesEven F U V c hc hF hF').mul_left
      (actualFactorCommutesEven (gradedDiff Q G p) U V d hd hQG hQG'))).smul_left _

#print axioms XuGap.actualOddDiff_product
#print axioms XuGap.actualFactorCommutesEven
#print axioms XuGap.actualOddDiff_product_remote
end XuGap