import XuGap.OriginalSelectedGaussianComponent944
import Step05ActualFirstMarkedRolePrice432

/-! The original actual selected Gaussian component receives one
positive polynomial product for a marked hCost envelope and the
actual physical score. Same covariance, rare roster, ratios, no
new measure or independent marks. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap
open scoped BigOperators Matrix ENNReal
variable {ι γ κ χ:Type}[Fintype ι][DecidableEq ι][Fintype γ]
  [Fintype κ][Fintype χ]

theorem actualFirstMarkedPolynomialProduct432
    (P W:(ι→ℝ)→ℝ)(S U:ℝ)(k m:ℕ)
    (hP:∀z,0≤P z ∧ P z≤S*(1+∑i,(z i)^2)^k)
    (hW:∀z,0≤W z ∧ W z≤U*(1+∑i,(z i)^2)^m)(z:ι→ℝ):
    0≤P z*W z ∧ P z*W z≤(S*U)*(1+∑i,(z i)^2)^(k+m):=by
  constructor
  · exact mul_nonneg (hP z).1 (hW z).1
  · calc
      _≤(S*(1+∑i,(z i)^2)^k)*(U*(1+∑i,(z i)^2)^m):=
        mul_le_mul (hP z).2 (hW z).2 (hW z).1 ((hP z).1.trans (hP z).2)
      _=_:=by rw [pow_add]; ring

theorem actualFirstMarkedPolynomialComponent432
    (C Q:Matrix ι ι ℝ) {K D a R B S U:ℝ}
    (hK:0<K)(hQ:Q.PosDef)(hC:Q*C=1)
    (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha:0≤a)(has:2*a≤1/(2*K))(e:κ×χ↪ι)
    (d:γ→ι→ℝ)(x:γ→ℝ)(F:γ→(ι→ℝ)→ℝ)
    (hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑i,d g i≤D)
    (hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*K))
    (hF:∀g z,0≤F g z)(hmF:∀g,Measurable (F g))
    (hf:∀g z,F g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    (k m:ℕ)(score W:(ι→ℝ)→ℝ)(hS:0≤S)(hU:0≤U)
    (hmS:Measurable score)(hmW:Measurable W)
    (hscore:∀z,0≤score z ∧ score z≤S*(1+∑i,(z i)^2)^k)
    (hW:∀z,0≤W z ∧ W z≤U*(1+∑i,(z i)^2)^m)
    (hB:0≤B):
    (∫⁻ z,ENNReal.ofReal (B*(∏g,F g z)*(score z*W z))*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)
      ∂originalGaussianMeasure944 Q)≤
      ENNReal.ofReal B*
        (ENNReal.ofReal ((∏g,x g)^4*Real.exp ((8+16*K*D)*(∑g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal ((S*U)^2*((2*(k+m)).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*(k+m))*Real.exp (3/4)))^(1/2:ℝ):=by
  exact originalSelectedGaussianComponent944 C Q hK hQ hC hcap ha has e d x F
    hd hx hD hsmall hF hmF hf (k+m) (fun z=>score z*W z) (fun _=>B)
    (mul_nonneg hS hU) (hmS.mul hmW)
    (actualFirstMarkedPolynomialProduct432 score W S U k m hscore hW)
    hB (fun _=>⟨hB,le_rfl⟩)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstMarkedPolynomialComponent432
