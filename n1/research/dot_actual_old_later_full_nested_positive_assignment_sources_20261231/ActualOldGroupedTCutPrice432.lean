import ActualOldRawGroupedBallCardPrice432
import ActualOldColorSpinBlockHSOperatorBound432
import ActualOldWilsonRawRange432
import ActualOldGroupedSignPositiveChain432

/-! Actual whole grouped T^k cutoff real positive support
price on the native old lattice. The scalar radial cap is
proved on every real U, including outside the admitted
weak support; not asserted to equal T^k there. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldGroupedCutoff_range432 (k:ℕ)(s:ℝ):
    0≤actualOldGroupedCutoff k s ∧ actualOldGroupedCutoff k s≤1 ∧
      (48*(1023/1024:ℝ)^(2*k)≤s→actualOldGroupedCutoff k s=0):=by
  let a:ℝ:=12*(1023/1024:ℝ)^(2*k)
  let b:ℝ:=48*(1023/1024:ℝ)^(2*k)
  have hab:a<b:=by
    have h:0<(1023/1024:ℝ)^(2*k):=by positivity
    dsimp [a,b]
    linarith
  have hf:∀x:ℝ,0≤expNegInvGlue x:=by
    intro x
    unfold expNegInvGlue
    split <;> positivity
  have hg:∀x>0,0<expNegInvGlue x:=by
    intro x hx
    simp [expNegInvGlue,hx,Real.exp_pos]
  have hd:0<expNegInvGlue (b-s)+expNegInvGlue (s-a):=by
    by_cases h:s<b
    · exact add_pos_of_pos_of_nonneg (hg _ (sub_pos.mpr h)) (hf _)
    · exact add_pos_of_nonneg_of_pos (hf _) (hg _ (by linarith))
  change 0≤expNegInvGlue (b-s)/(expNegInvGlue (b-s)+expNegInvGlue (s-a)) ∧
    expNegInvGlue (b-s)/(expNegInvGlue (b-s)+expNegInvGlue (s-a))≤1 ∧
    (b≤s→expNegInvGlue (b-s)/(expNegInvGlue (b-s)+expNegInvGlue (s-a))=0)
  refine ⟨div_nonneg (hf _) hd.le,(div_le_one hd).2 (by linarith [hf (s-a)]),?_⟩
  intro h
  simp [expNegInvGlue,not_lt_of_ge (sub_nonpos.mpr h)]

theorem actualOldBlockHSsq_smul432 (a:ℂ)(B:OldColorSpinBlock):
    actualOldBlockHSsq (a • B)=‖a‖^2*actualOldBlockHSsq B:=by
  unfold actualOldBlockHSsq
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

/-- The complete actual 12×12 block HS squared is bounded
by the literal larger radial cutoff, globally all real U. -/
theorem actualOldGroupedTBlock_HSsq_cap432 (k:ℕ)(U:Config n)(x y:Site n):
    actualOldBlockHSsq (actualOldGroupedTBlock k (actualOldGroupedCutoff k) U x y)
      ≤48*(1023/1024:ℝ)^(2*k):=by
  let B:=actualOldSiteBlock ((slack (wilsonH U))^k) x y
  let s:=actualOldBlockHSsq B
  obtain ⟨h0,h1,hz⟩:=actualOldGroupedCutoff_range432 k s
  have hs:0≤s:=by unfold s actualOldBlockHSsq; exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>sq_nonneg _
  have hc:0≤48*(1023/1024:ℝ)^(2*k):=by positivity
  change actualOldBlockHSsq ((actualOldGroupedCutoff k s:ℂ) • B)≤_
  rw [actualOldBlockHSsq_smul432,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  by_cases h:48*(1023/1024:ℝ)^(2*k)≤s
  · simp [hz h,hc]
  · have h2:(actualOldGroupedCutoff k s)^2≤1:=by nlinarith
    exact (mul_le_of_le_one_left hs h2).trans (le_of_not_ge h)

/-- Physical positive row price using actual native old range.
The fixed 12×12 operator norm ≤ HS finite-matrix theorem is
actualOldColorSpinBlock_opNorm_le_HS432; never treats arbitrary
entry norms as operator norms. All radial/range/geometry pieces
are the literal actual source above. -/
def actualOldGroupedTCutPrice432(k:ℕ)(x y:Site n):ℝ:=
  actualOldRawGroupedBallPrice432 (2*k) (Real.sqrt 48*(1023/1024:ℝ)^k) x y

theorem actualOldGroupedTCutPrice_row432(k:ℕ)(x:Site n):
    (∑y:Site n,actualOldGroupedTCutPrice432 k x y)≤
      (4*k+1:ℝ)^4*(Real.sqrt 48*(1023/1024:ℝ)^k):=by
  unfold actualOldGroupedTCutPrice432
  have h:=actualOldRawGroupedBallPrice_row432 (2*k) (Real.sqrt 48*(1023/1024:ℝ)^k)
    (by positivity) x
  convert h using 1 <;> push_cast <;> ring

theorem actualOldGroupedTCutPrice_bound432(k:ℕ)(U:Config n)(x y:Site n):
    ‖actualOldGroupedTBlock k (actualOldGroupedCutoff k) U x y‖≤
      actualOldGroupedTCutPrice432 k x y:=by
  classical
  have hRange:ActualOldBlockRange432 (fun V=>(slack (wilsonH V))^k) (2*k):=by
    simpa [Nat.mul_comm] using (actualOldSlackRange432 (n:=n)).pow k
  by_cases h:y∈actualOldRawBall432 x (2*k)
  · unfold actualOldGroupedTCutPrice432 actualOldRawGroupedBallPrice432
    rw [if_pos h]
    refine (actualOldColorSpinBlock_opNorm_le_HS432 _).trans ((Real.sqrt_le_sqrt (actualOldGroupedTBlock_HSsq_cap432 k U x y)).trans_eq ?_)
    rw [pow_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]
  · have hn:¬actualOldRouteReach432 x y (2*k):=by simpa [actualOldRawBall432] using h
    rw [actualOldGroupedTBlock,hRange.zero U x y hn]
    simp [actualOldGroupedTCutPrice432,actualOldRawGroupedBallPrice432,h]

end
end XuGap.ActualMicroscopicRowsU01
