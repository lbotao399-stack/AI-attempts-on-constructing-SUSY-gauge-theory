import XuGap.ActualOriginalWindowGaussianDiagonalMoment
namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- Actual diagonal Gaussian pair integrability, required before
expanding finite transformed moments. Every factor has degree at
most two and the same strictly positive diagonal precision. -/
theorem actualWindowGaussianDiagIntegrable (q:ι→ℝ) (hq:∀ i,0<q i) (i j:ι):
    Integrable (fun z:ι→ℝ=>z i*z j*(∏ k,Real.exp (-(q k/2)*(z k)^2))) :=by
  let g:=fun k:ι=>fun x:ℝ=>Real.exp (-(q k/2)*x^2)
  let f:=fun k:ι=>fun x:ℝ=>((if k=i then x else 1)*(if k=j then x else 1))*g k x
  have hprod(z:ι→ℝ):z i*z j*(∏ k,g k (z k))=∏ k,f k (z k):=by
    simp only [f,Finset.prod_mul_distrib]
    simp
  change Integrable (fun z:ι→ℝ=>z i*z j*(∏ k,g k (z k)))
  simp_rw [hprod]
  apply Integrable.fintype_prod
  intro k
  have hk:0<q k/2:=by linarith [hq k]
  by_cases hki:k=i <;> by_cases hkj:k=j
  · have hI2:=integrable_rpow_mul_exp_neg_mul_sq hk (s:=((2:Nat):ℝ)) (by norm_num : (-1:ℝ)<((2:Nat):ℝ))
    have he:f k=(fun x:ℝ=>x^2*Real.exp (-(q k/2)*x^2)):=by
      funext x
      dsimp [f,g]
      rw [if_pos hki,if_pos hkj,pow_two]
    rw [he]
    simpa only [Real.rpow_natCast] using hI2
  · have he:f k=(fun x:ℝ=>x*Real.exp (-(q k/2)*x^2)):=by
      funext x
      dsimp [f,g]
      rw [if_pos hki,if_neg hkj,mul_one]
    rw [he]
    exact integrable_mul_exp_neg_mul_sq hk
  · have he:f k=(fun x:ℝ=>x*Real.exp (-(q k/2)*x^2)):=by
      funext x
      dsimp [f,g]
      rw [if_neg hki,if_pos hkj,one_mul]
    rw [he]
    exact integrable_mul_exp_neg_mul_sq hk
  · have he:f k=(fun x:ℝ=>Real.exp (-(q k/2)*x^2)):=by
      funext x
      dsimp [f,g]
      rw [if_neg hki,if_neg hkj,one_mul,one_mul]
    rw [he]
    exact integrable_exp_neg_mul_sq hk
#print axioms actualWindowGaussianDiagIntegrable
end
end XuGap
