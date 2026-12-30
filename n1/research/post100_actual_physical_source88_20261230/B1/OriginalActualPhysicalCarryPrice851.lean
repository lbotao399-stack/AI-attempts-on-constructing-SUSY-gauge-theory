import OriginalActualPhysicalRowPriceBinding851

/-! Original compact coarse carry and actual fine/noise M-pull bound.
Strong compact plaquette is clamped, retained transported second row
uses its genuine physical selector/weighted ell row cost. So the small
pull fed to the direct linear/quadratic seed prices is derived from
the true M-row cap and actual compact field, not supplied separately. -/
namespace XuGap.ActualPhysicalCarryPrice851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualPhysicalRowsBuild851 ActualPhysicalRowPointwisePrice851
 ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section

theorem clamp_mul_le (t r:ℝ)(ht:0≤t)(hr:0≤r):clamp t r*r≤t:=by
  by_cases h:r≤t
  · rw [clampSmall t r hr h,one_mul]
    exact h
  · have hlt:t<r:=lt_of_not_ge h
    rw [clampLarge t r ht hlt,div_mul_cancel₀ _ (ne_of_gt (ht.trans_lt hlt))]

theorem directClampAbs (U:SU2)(c t:ℝ)(hc:0≤c)(ht:0≤t)(i:Fin 3):
    |clamp t (chord U)*(c*curvature U i)|≤c*t:=by
  have hr:0≤chord U:=Real.sqrt_nonneg _
  have ha:=clampBounds t (chord U) ht hr
  rw [abs_mul,abs_of_nonneg ha.1,abs_mul,abs_of_nonneg hc]
  calc
    _ ≤ clamp t (chord U)*(c*chord U):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (curvatureAbs U i) hc) ha.1
    _ = c*(clamp t (chord U)*chord U):=by ring
    _ ≤ _ :=mul_le_mul_of_nonneg_left (clamp_mul_le t (chord U) ht hr) hc

variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
/-- True coarse carry physical bound, with actual coarse transported
row price on the same original retained selector and actual group field. -/
theorem evalCarryAbs (hT:0≤X.tc)(Lcap:ℝ)(_hL:0≤Lcap)
    (hell:∀ p:C,∀ c:Fin 3,
      ∑ q:C×Fin 3,|X.ellc (p,c) q| *Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (q:CC C):
    |carry X.eval q|≤max (Real.sqrt X.cdc) Lcap*X.tc:=by
  rcases q with ⟨p,i,c⟩
  fin_cases i
  · have h :=directClampAbs (X.coarseGroup p) (Real.sqrt X.cdc) X.tc (Real.sqrt_nonneg _) hT c
    change |clamp X.tc (chord (X.coarseGroup p))*(Real.sqrt X.cdc*curvature (X.coarseGroup p) c)|≤
      max (Real.sqrt X.cdc) Lcap*X.tc
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT)
  · by_cases hm:X.eval.maskc p=true
    · have hret:retained X.tc X.rsel X.dc (fun z=>chord (X.coarseGroup z)) p=true:=hm
      have h:=retainedCurvatureRow X.tc X.rsel Lcap hT X.coarseGroup X.dc X.ellc p c hret (hell p c)
      change |(if X.eval.maskc p then
        (X.ellc*ᵥ(fun q:C×Fin 3=>curvature (X.coarseGroup q.1) q.2)) (p,c) else 0)|≤_
      rw [if_pos hm]
      exact h.trans (by rw [mul_comm X.tc Lcap]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT)
    · change |(if X.eval.maskc p then _ else 0:ℝ)|≤_
      rw [if_neg hm,abs_zero]
      positivity

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
/-- Literal M row absolute sum implies the actual small pull on its
native fine/noise index. The true physical coarse carry already bounded
above; no independent row-vector amplitude premise. -/
theorem evalPullAbs (hT:0≤X.tc)(Lcap Bcap:ℝ)(hL:0≤Lcap)(_hB:0≤Bcap)
    (hell:∀ p:C,∀ c:Fin 3,
      ∑ q:C×Fin 3,|X.ellc (p,c) q| *Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (i:InputRow F B)(hM:∑ q:CC C,|X.M i q|≤Bcap):
    |pull X.eval i|≤Bcap*(max (Real.sqrt X.cdc) Lcap*X.tc):=by
  let a:=max (Real.sqrt X.cdc) Lcap*X.tc
  have ha:0≤a:=by dsimp [a]; positivity
  change |(X.M*ᵥcarry X.eval) i|≤Bcap*a
  unfold Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ q:CC C,|X.M i q*carry X.eval q|:=Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q:CC C,|X.M i q| * |carry X.eval q|:=by simp only [abs_mul]
    _ ≤ ∑ q:CC C,|X.M i q| *a:=by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left (evalCarryAbs X hT Lcap hL hell q) (abs_nonneg _)
    _ = (∑ q:CC C,|X.M i q|)*a:=by rw [Finset.sum_mul]
    _ ≤ _ :=mul_le_mul_of_nonneg_right hM ha

end
end XuGap.ActualPhysicalCarryPrice851
#print axioms XuGap.ActualPhysicalCarryPrice851.clamp_mul_le
#print axioms XuGap.ActualPhysicalCarryPrice851.directClampAbs
#print axioms XuGap.ActualPhysicalCarryPrice851.evalCarryAbs
#print axioms XuGap.ActualPhysicalCarryPrice851.evalPullAbs
