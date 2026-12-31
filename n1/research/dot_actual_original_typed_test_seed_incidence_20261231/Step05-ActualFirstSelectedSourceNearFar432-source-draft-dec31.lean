import Step05ActualSelectedWeightedGramFromMixedRows432
import OriginalActualSelectedWindowMean851

/-! Actual first selected j weighted column read, with near good
row offset and distant rough offset priced separately on the
same original row source. No assertion global f small. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

theorem actualFirstSelectedSourceNearFar432
    (w:Windows I G)(A:Rows G R)(dR:R→G→ℝ)(i:G)(a b K Fgood Frough:ℝ)
    (ha:0≤a)(hb:0≤b)(hK:0≤K)(hg:0≤Fgood)(hf:0≤Frough)
    (hd:∀r,0≤dR r i)
    (hcol:∑r:R,actualFirstMixedRowWeight432 w A dR a r i≤K)
    (hgood:∀r,dR r i≤b→|A.f r|≤Fgood)
    (hrough:∀r,b<dR r i→|A.f r|≤Frough):
    |fullSelectedSource w A i|≤K*(Fgood+Real.exp (-a*b)*Frough):=by
  classical
  unfold fullSelectedSource
  calc
    _≤∑r:R,|w.coeff A r i|*|A.f r|:=by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun r:R=>w.coeff A r i*A.f r) Finset.univ
    _≤∑r:R,actualFirstMixedRowWeight432 w A dR a r i*
        (Fgood+Real.exp (-a*b)*Frough):=by
      apply Finset.sum_le_sum
      intro r _
      unfold actualFirstMixedRowWeight432
      have hw:0≤|w.coeff A r i|:=abs_nonneg _
      by_cases h:dR r i≤b
      · have he:1≤Real.exp (a*dR r i):=Real.one_le_exp (mul_nonneg ha (hd r))
        calc
          _≤|w.coeff A r i|*Fgood:=mul_le_mul_of_nonneg_left (hgood r h) hw
          _≤|w.coeff A r i|*Real.exp (a*dR r i)*Fgood:=by
            nlinarith only [mul_nonneg hw hg,mul_le_mul_of_nonneg_left he (mul_nonneg hw hg)]
          _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (mul_nonneg (Real.exp_nonneg _) hf)) (mul_nonneg hw (Real.exp_nonneg _))
      · have he:1≤Real.exp (a*dR r i)*Real.exp (-a*b):=by
          rw [←Real.exp_add]
          exact Real.one_le_exp (by nlinarith only
            [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) ha])
        calc
          _≤|w.coeff A r i|*Frough:=mul_le_mul_of_nonneg_left (hrough r (lt_of_not_ge h)) hw
          _≤|w.coeff A r i|*(Real.exp (a*dR r i)*Real.exp (-a*b))*Frough:=by
            nlinarith only [mul_nonneg hw hf,mul_le_mul_of_nonneg_left he (mul_nonneg hw hf)]
          _≤_:=by
            rw [show |w.coeff A r i|*(Real.exp (a*dR r i)*Real.exp (-a*b))*Frough=
              |w.coeff A r i|*Real.exp (a*dR r i)*(Real.exp (-a*b)*Frough) by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hw (Real.exp_nonneg _))
    _=(∑r:R,actualFirstMixedRowWeight432 w A dR a r i)*
      (Fgood+Real.exp (-a*b)*Frough):=by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right hcol (by positivity)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSelectedSourceNearFar432
