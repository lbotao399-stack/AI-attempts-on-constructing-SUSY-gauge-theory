import XuGap.ActualU2GaugeMass

/-! Positive actual original gauge collar on an explicit sufficiently
small norm neighborhood. This removes the old admission callback from
pointwise results on a yet smaller actual cutoff, without altering the
full original gauge law. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open MeasureTheory Matrix Complex
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

theorem oldFundEntryNormLe432 (A:Mat2)(i j:Fin 2):‖A i j‖≤‖A‖:=by
  let v:EuclideanSpace ℂ (Fin 2):=EuclideanSpace.single j 1
  have hv:‖v‖=1:=by simp [v,EuclideanSpace.norm_single]
  have hl:=Matrix.l2_opNorm_mulVec A v
  rw [hv,mul_one] at hl
  let w:EuclideanSpace ℂ (Fin 2):=(WithLp.equiv 2 (Fin 2→ℂ)).symm (A*ᵥ fun j=>v j)
  have hw:w i=A i j:=by simp [w,v,Matrix.mulVec,dotProduct,EuclideanSpace.single_apply,mul_ite]
  exact hw ▸ (PiLp.norm_apply_le w i).trans hl

theorem oldTinyStarBumpPositive432 (u:Mat2)(h:‖u-1‖≤1/120000):0<cutoffBump (star u):=by
  have hn:‖(1:Mat2)-star u‖≤1/120000:=by
    calc
      _=‖star u-1‖:=norm_sub_rev _ _
      _=‖star (u-1)‖:=by rw [star_sub,star_one]
      _=‖u-1‖:=norm_star _
      _≤_:=h
  have h0:= (Complex.re_le_norm (((1:Mat2)-star u) 0 0)).trans ((oldFundEntryNormLe432 _ 0 0).trans hn)
  have h1:= (Complex.re_le_norm (((1:Mat2)-star u) 1 1)).trans ((oldFundEntryNormLe432 _ 1 1).trans hn)
  simp [Matrix.sub_apply,Matrix.one_apply] at h0 h1
  have ht:2-traceReal (star u)≤2*(1/120000):=by
    unfold traceReal Matrix.trace
    rw [Fin.sum_univ_two,Complex.add_re]
    simp [Matrix.diag,Matrix.star_apply]
    linarith
  unfold cutoffBump
  rw [if_pos (by nlinarith [ht])]
  exact Real.exp_pos _

theorem oldTinyCollarPositive432 (u:Mat2)(h:‖u-1‖≤1/120000):0<collar u:=by
  let f:SU2→ℝ:=fun v=>cutoffBump (fundamental v)*cutoffBump (star u*fundamental v)
  have hc:Continuous f:=(cutoffBump_continuous.comp fundamental_continuous).mul
    (cutoffBump_continuous.comp (continuous_const.mul fundamental_continuous))
  have hi:Integrable f gaugeHaar:=hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hp:0≤f:=fun v=>mul_nonneg (bump_nonnegative _) (bump_nonnegative _)
  have hf:0<f 1:=by
    change 0<cutoffBump (fundamental (1:SU2))*cutoffBump (star u*fundamental (1:SU2))
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl,mul_one]
    apply mul_pos
    · have h1:‖(1:Mat2)-1‖≤1/120000:=by norm_num
      simpa only [star_one] using oldTinyStarBumpPositive432 1 h1
    · exact oldTinyStarBumpPositive432 u h
  exact integral_pos_of_integrable_nonneg_nonzero hc hi hp hf.ne'

theorem oldTinyGaugeDensityPositive432 (β:ℝ)(U:Config n)
    (h:∀x:Site n,∀i j:Fin 4,i≠j→‖plaquette U x i j-(1:Mat2)‖≤1/120000):
    0<gaugeDensity β U:=by
  unfold gaugeDensity
  apply Finset.prod_pos
  intro x _
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split
  · rename_i hij
    exact mul_pos (Real.exp_pos _) (oldTinyCollarPositive432 _ (h x i j (ne_of_lt hij)))
  · norm_num
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldTinyGaugeDensityPositive432
