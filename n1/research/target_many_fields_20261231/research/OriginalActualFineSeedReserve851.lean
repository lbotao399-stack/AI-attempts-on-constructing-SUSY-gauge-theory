import OriginalActualOmittedSecondaryTransportPrice851

/-! Actual direct fine seed prices and the retained/omitted secondary
row combined on the same physical input. The negative secondary loss
is not an independent energy E(label); it is the true transported ell
row and its actual M carry. -/
namespace XuGap.ActualFineSeedReserve851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowPointwisePrice851
 ActualPhysicalCarryPrice851 ActualPhysicalRowsBuild851
 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualOmittedSecondaryTransportPrice851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def fineDirectReserve (δ:ℝ)(p:F):ℝ:=
    if chord (X.fineGroup p)≤X.t then
      if δ*X.t≤chord (X.fineGroup p) then X.cd*chord (X.fineGroup p)^2/4 else 0
    else X.bf*X.t*chord (X.fineGroup p)/2

def fineDirect (p:F):ℝ:=
  directEnergy (clipped X.cd X.bf X.t (chord (X.fineGroup p))) (Real.sqrt X.cd)
    (X.fineGroup p) (fun c=>pull X.eval (.inl (p,0,c)))

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualDirectReserve (δ Vcap:ℝ)(hcd:0≤X.cd)(hv:0≤Vcap)
    (hsmall:12*Vcap≤Real.sqrt X.cd*δ*X.t)(hlinear:6*Vcap*Real.sqrt X.cd≤X.bf*X.t)
    (hV:∀ p:F,∀ a:Fin 3,|pull X.eval (.inl (p,0,a))|≤Vcap)(p:F):
    fineDirectReserve X δ p≤fineDirect X p:=by
  unfold fineDirectReserve fineDirect clipped
  by_cases h:chord (X.fineGroup p)≤X.t
  · rw [if_pos h,if_pos h]
    by_cases hs:δ*X.t≤chord (X.fineGroup p)
    · rw [if_pos hs]
      have hprice:=physicalQuadraticStrong (Real.sqrt X.cd) Vcap δ X.t
        (Real.sqrt_nonneg _) hv (X.fineGroup p)
        (fun a=>pull X.eval (.inl (p,0,a))) (hV p) hs hsmall
      simpa only [Real.sq_sqrt hcd] using hprice
    · rw [if_neg hs]
      have hprice:=directQuadraticNonneg (Real.sqrt X.cd) (X.fineGroup p)
        (fun a=>pull X.eval (.inl (p,0,a)))
      simpa only [Real.sq_sqrt hcd] using hprice
  · rw [if_neg h,if_neg h]
    exact physicalLinearStrong _ _ _ _ (Real.sqrt_nonneg _) hv _ _ (hV p) hlinear

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
/-- Same literal fine energy, split only into its true direct and
transported secondary component, with both actual carry rows. -/
theorem actualFineSplit (hcd:0≤X.cd)(p:F):
    fineEnergy X.eval p=fineDirect X p+
      secondaryEnergy (X.eval.mask p) (fun c=>e X.fineGroup X.ell p c)
        (fun c=>pull X.eval (.inl (p,1,c))) :=by
  rw [evalFineRow X p hcd]
  unfold fineDirect
  rw [Real.sq_sqrt hcd]
  rfl

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
/-- The negative secondary row is zero in the lower bound on the
retained branch and is charged by actual row amplitude on the omitted
branch. The proof never changes the physical selector into a numeric
zero or drops the direct/noise/clipped distinction. -/
theorem actualSecondaryLower (Vcap:ℝ)
    (hV:∀ p:F,∀ a:Fin 3,|pull X.eval (.inl (p,1,a))|≤Vcap)(p:F):
    -(if X.eval.mask p then 0 else Vcap*(∑ a:Fin 3,|e X.fineGroup X.ell p a|))≤
      secondaryEnergy (X.eval.mask p) (fun a=>e X.fineGroup X.ell p a)
        (fun a=>pull X.eval (.inl (p,1,a))) :=by
  cases hm:X.eval.mask p
  · simp only [Bool.false_eq_true,if_false]
    refine (neg_le_neg ?_).trans (omittedSecondaryLoss _ _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_right (hV p a) (abs_nonneg _))
  · simp only [if_true,neg_zero,retainedSecondarySquare]
    positivity

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualFineLower (δ Vcap:ℝ)(hcd:0≤X.cd)(hv:0≤Vcap)
    (hsmall:12*Vcap≤Real.sqrt X.cd*δ*X.t)(hlinear:6*Vcap*Real.sqrt X.cd≤X.bf*X.t)
    (hV:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,|pull X.eval (.inl (p,i,a))|≤Vcap)(p:F):
    fineDirectReserve X δ p-
      (if X.eval.mask p then 0 else Vcap*(∑ a:Fin 3,|e X.fineGroup X.ell p a|))≤fineEnergy X.eval p:=by
  rw [actualFineSplit X hcd p,sub_eq_add_neg]
  exact add_le_add (actualDirectReserve X δ Vcap hcd hv hsmall hlinear (fun p a=>hV p 0 a) p)
    (actualSecondaryLower X Vcap (fun p a=>hV p 1 a) p)

end
end XuGap.ActualFineSeedReserve851
#print axioms XuGap.ActualFineSeedReserve851.actualDirectReserve
#print axioms XuGap.ActualFineSeedReserve851.actualFineSplit
#print axioms XuGap.ActualFineSeedReserve851.actualSecondaryLower
#print axioms XuGap.ActualFineSeedReserve851.actualFineLower
