import ActualOldNativeUniformCpreUniformCap432
import ActualOldNativeTBeforeLAliasBound432

/-! Full actual C3 with fixed positive complement, complex cap
and derivative cap on a common smaller strip. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

theorem actualOldNativeDnextEntryBound432(r:ℕ)(p:HistMomentum)(w:ℝ)(hw:0≤w)
    (hy:∀i,|(p i).im|≤w)(a:HistFace (r+1))(b:HistFace r):
    ‖histDnext r p a b‖≤(r+1)*(Real.exp w+1):=by
  unfold histDnext
  calc
    _≤∑i∈a.val,‖if a.val.erase i=b.val then
      (-1:ℂ)^((a.val.filter (fun t=>t < i)).card)*histQ p i else 0‖:=norm_sum_le _ _
    _≤∑i∈a.val,(Real.exp w+1):=by
      apply Finset.sum_le_sum
      intro i _
      split
      · rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
        exact actualHistQUpper432 p i w (hy i)
      · rw [norm_zero];positivity
    _=_:=by simp [a.property,nsmul_eq_mul] <;> ring

theorem actualOldNativeC3EntryCap432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)
    (γ w M:ℝ)(hw:0≤w)(hM:0≤M)
    (hB:∀p∈actualHistoryComplexBox432 w,∀I J,‖histDoubleBianchiLift F p I J‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(a b:HistFace 3):
    ‖actualC3FromDefect F γ p a b‖≤Real.exp (6*w)*M + |γ| * (4*(Real.exp w+1))^2:=by
  let H:=4*(Real.exp w+1)
  have hH:0≤H:=by unfold H;positivity
  have h1:∀i j,‖histDnext 3 p i j‖≤H:=
    fun i j=>by
      have h:=actualOldNativeDnextEntryBound432 3 p w hw (fun i=>(hp i).2.le) i j
      norm_num at h
      exact h
  have h2:∀i j,‖histDnextStar 3 p i j‖≤H:=by
    intro i j
    unfold histDnextStar
    rw [Matrix.transpose_apply]
    have h:=actualOldNativeDnextEntryBound432 3 (-p) w hw (fun k=>by simpa using (hp k).2.le) j i
    norm_num at h
    exact h
  have hc:Fintype.card (HistFace 4)=1:=by decide
  have hprod:=actualOldNativeMfMatMulEntryBound432 (histDnextStar 3 p) (histDnext 3 p) H H hH hH h2 h1 a b
  rw [hc] at hprod
  have hEq:actualC3FromDefect F γ p=actualC3FromDefect F 0 p+(γ:ℂ) • (histDnextStar 3 p*histDnext 3 p):=by
    unfold actualC3FromDefect;simp
  rw [hEq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤‖actualC3FromDefect F 0 p a b‖+‖(γ:ℂ)*(histDnextStar 3 p*histDnext 3 p) a b‖:=norm_add_le _ _
    _≤Real.exp (6*w)*M + |γ| * (4*(Real.exp w+1))^2:=by
      apply add_le_add (actualOldNativeCpreEntryCap432 F w M hw hM hB p hp a b)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg γ)
      simpa [H,pow_two] using hprod

theorem actualOldNativeC3DerivativeCap432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)
    (γ w M:ℝ)(hw:0<w)(hM:0≤M)
    (hA:∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) (actualHistoryComplexBox432 w))
    (hB:∀p∈actualHistoryComplexBox432 w,∀I J,‖histDoubleBianchiLift F p I J‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (w/2))(a b:HistFace 3):
    ‖fderiv ℂ (fun q=>actualC3FromDefect F γ q a b) p‖≤8*(Real.exp (6*w)*M + |γ| * (4*(Real.exp w+1))^2)/w:=
  actualOldNativeDifferentiableBoxFDerivCap432 _ w _ hw (by positivity)
    (fun p hp=>actualOldNativeC3FromDefectDifferentiable432 F γ w hA p hp a b)
    (fun p hp=>actualOldNativeC3EntryCap432 F γ w M hw.le hM hB p hp a b) p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3DerivativeCap432
