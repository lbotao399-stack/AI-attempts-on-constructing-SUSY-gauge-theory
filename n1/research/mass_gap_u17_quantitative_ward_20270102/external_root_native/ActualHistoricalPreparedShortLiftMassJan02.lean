import ActualHistoricalPreparedShortEJan02

/-! Exact original centered-lift second-moment budget for an
actual old grouped E pair and literal finite tie roster. The
genuine signed seam has modulus one in the original AP kernel.
Geometry receipts refer to the actual complete previous support
and actual centered representative, not an unrelated displacement.
Native source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathSeam948
  XuGap.ActualNativePathSeam948
open scoped BigOperators
noncomputable section

def actualHistoricalLiftL1Jan02(z:LiftVector):ℝ:=
  ∑i:Fin 4,|(z i:ℝ)|

def actualHistoricalLiftWeightJan02(rho:ℝ)(z:LiftVector):ℝ:=
  (1+actualHistoricalLiftL1Jan02 z)^2*
    Real.exp (rho*actualHistoricalLiftL1Jan02 z)

theorem actualHistoricalLiftL1NonnegJan02(z:LiftVector):
    0≤actualHistoricalLiftL1Jan02 z:=
  Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem actualHistoricalLiftWeightNonnegJan02(rho:ℝ)(z:LiftVector):
    0≤actualHistoricalLiftWeightJan02 rho z:=
  mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)

/-- Actual Cancellation §3: |z|_1<=8*d_o(B), and the connected
b-ball cover gives |z|_1<=4*n*(2b+1). Choose the genuinely
positive compatible input rate no larger than 1/(8(2b+1)).
The resulting weight is paid by the original SECOND slot
moment and spare cover, not a fourth fine moment. -/
theorem actualHistoricalLiftWeightFromCoverJan02(rho far n b:ℝ)(z:LiftVector)
    (hrho:0≤rho)(hfar:0≤far)(hn:0≤n)(hb:0≤b)
    (hRate:rho≤1/(8*(2*b+1)))
    (hFar:actualHistoricalLiftL1Jan02 z≤8*far)
    (hCover:actualHistoricalLiftL1Jan02 z≤4*n*(2*b+1)):
    actualHistoricalLiftWeightJan02 rho z≤64*(1+far)^2*Real.exp n:=by
  have h0:=actualHistoricalLiftL1NonnegJan02 z
  have hsq:(1+actualHistoricalLiftL1Jan02 z)^2≤64*(1+far)^2:=by
    have hlin:1+actualHistoricalLiftL1Jan02 z≤8*(1+far):=by linarith
    exact (pow_le_pow_left₀ (by linarith) hlin 2).trans_eq (by ring)
  have hden:0<8*(2*b+1):=by linarith
  have hr:(rho*(8*(2*b+1)))≤1:= (le_div_iff₀ hden).mp hRate
  have hExp:rho*actualHistoricalLiftL1Jan02 z≤n:=by
    calc
      _≤rho*(4*n*(2*b+1)):=mul_le_mul_of_nonneg_left hCover hrho
      _=(rho*(8*(2*b+1)))*(n/2):=by ring
      _≤1*(n/2):=mul_le_mul_of_nonneg_right hr (by positivity)
      _≤n:=by linarith
  unfold actualHistoricalLiftWeightJan02
  exact mul_le_mul hsq (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by positivity)

section Tie
variable {n:ℕ}[NeZero n]
local instance (x y:Site n):Fintype (ActualOldShortTieChoice432 x y):=by
  classical infer_instance
local instance (x y:Site n):Nonempty (ActualOldShortTieChoice432 x y):=
  ⟨⟨fun _=>false,by simp⟩⟩

/-- Original stored seam sign is its own inverse (actual spinSeam_sq
from e63c800a8747450cfba2a12fb6cb27f450ea23d3). Its signed path
uses the exact negative predecessor before multiplication. -/
theorem actualHistoricalStoredSeamNormJan02(x:Site n)(j:Fin 4):
    ‖spinSeam x j‖=1:=by
  have hs:=congrArg (fun z:ℂ=>‖z‖) (spinSeam_sq x j)
  rw [norm_mul,norm_one] at hs
  nlinarith [norm_nonneg (spinSeam x j)]

theorem actualHistoricalSignedSeamNormJan02(x:Site n)(s:Step):
    ‖signedSeam x s‖=1:=by
  cases s <;> simp only [signedSeam,actualHistoricalStoredSeamNormJan02]

theorem actualHistoricalSignedPathSeamNormJan02(x:Site n)(p:List Step):
    ‖signedPathSeam x p‖=1:=by
  induction p generalizing x with
  | nil=>simp [signedPathSeam]
  | cons s p ih=>
    simp [signedPathSeam,norm_mul,actualHistoricalSignedSeamNormJan02,ih]

/-- The original equal positive tie fractions have unit total
absolute weight; the two tied signs remain distinct labels. -/
theorem actualHistoricalShortTieWeightNormSumJan02(x y:Site n):
    (∑c:ActualOldShortTieChoice432 x y,‖actualOldShortTieWeight432 x y‖)=1:=by
  have h:Fintype.card (ActualOldShortTieChoice432 x y)>0:=Fintype.card_pos
  have hR:(Fintype.card (ActualOldShortTieChoice432 x y):ℝ)≠0:=by exact_mod_cast h.ne'
  simp [actualOldShortTieWeight432,norm_div,Finset.sum_const,nsmul_eq_mul,hR]

/-- One actual physical opposite-charge pair's full original
centered-lift contribution before aggregation at a fixed
displacement. The seam factor of the original signed route
is not removed before evaluating its physical lift. -/
def actualHistoricalShortPairLiftMassJan02(rho:ℝ)(x y:Site n)(v:ℂ):ℝ:=
  ∑c:ActualOldShortTieChoice432 x y,
    actualHistoricalLiftWeightJan02 rho (actualOldShortCenteredLift432 x y c)*
      ‖actualOldShortTieWeight432 x y*
        signedPathSeam x (canonicalRoute (actualOldShortCenteredLift432 x y c))*v‖

theorem actualHistoricalShortPairLiftMassLeJan02(rho B:ℝ)(x y:Site n)(v:ℂ)
    (hB:0≤B)
    (hWeight:∀c:ActualOldShortTieChoice432 x y,
      actualHistoricalLiftWeightJan02 rho (actualOldShortCenteredLift432 x y c)≤B)
    :
    actualHistoricalShortPairLiftMassJan02 rho x y v≤B*‖v‖:=by
  unfold actualHistoricalShortPairLiftMassJan02
  calc
    _≤∑c:ActualOldShortTieChoice432 x y,
        (B*‖v‖)*‖actualOldShortTieWeight432 x y‖:=by
      apply Finset.sum_le_sum
      intro c _
      rw [norm_mul,norm_mul,actualHistoricalSignedPathSeamNormJan02,mul_one]
      have h:=mul_le_mul_of_nonneg_right (hWeight c)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact h.trans_eq (by ring)
    _=B*‖v‖:=by
      rw [←Finset.mul_sum,actualHistoricalShortTieWeightNormSumJan02,mul_one]

end Tie
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalLiftWeightFromCoverJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalShortPairLiftMassLeJan02
