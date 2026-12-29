import XuGap.ActualStationaryCoverCharacterPowers948
import XuGap.ActualStationaryCoverTaylorSign948

/-! True character-periodized lifted square minus one equals
the actual finite defect. All subtraction and unit reads use
the same common cover and absolute row estimates. -/
noncomputable section
namespace XuGap.ActualStationaryCoverDefectRead948
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverGenericCharacter948
open XuGap.ActualStationaryCoverCharacterPowers948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [Fintype I] [AddCommGroup L] [DecidableEq L] [NormedAlgebra ℂ A] [NormOneClass A] in
theorem period_sub (shift:I→L→I) (F G:I→L→A)
    (hF:∀x,Summable (fun r:L=>‖F x r‖)) (hG:∀x,Summable (fun r:L=>‖G x r‖))
    (x y:I):
    period shift (fun z r=>F z r-G z r) x y=period shift F x y-period shift G x y:=by
  unfold period
  rw [←(Summable.of_norm (cut_summable shift F hF x y)).tsum_sub
       (Summable.of_norm (cut_summable shift G hG x y))]
  apply tsum_congr
  intro r
  by_cases h:shift x r=y <;> simp [h]

theorem phase_defect_read (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (hs0:∀x,shift x 0=x) (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (φ:I→L→ℂ) (hφ0:∀x,φ x 0=1)
    (hφ:∀x r s,φ x (r+s)=φ x r*φ (shift x r) s) (hφn:∀x r,‖φ x r‖=1)
    (F E:I→L→A) (C:ℝ) (hC:0≤C) (hF:CoverBound w F C)
    (he:∀x r,E x r=coverMul shift F F x r-oneCover x r):
    periodMat shift (actPhase φ E)=(periodMat shift (actPhase φ F))^2-1:=by
  ext x y
  have hs(H:I→L→A)(D:ℝ)(hH:CoverBound w H D)(z:I):
      Summable (fun r:L=>‖actPhase φ H z r‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hH z).1
    intro r
    unfold actPhase
    rw [norm_smul,hφn,one_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (H z r))
  have hE:actPhase φ E=(fun z r=>actPhase φ (coverMul shift F F) z r-actPhase φ oneCover z r):=by
    funext z r
    unfold actPhase
    rw [he,smul_sub]
  unfold periodMat
  rw [hE,period_sub shift _ _
    (hs _ _ (cover_mul_bound w hw ht shift F F C C hC hF hF))
    (hs _ _ (oneCover_bound w h0))]
  -- Direct character product gives the finite square independent
  -- of any abstract cover unit simplification.
  have hprod:=phase_period_product shift hshift φ hφ hφn F F
      (fun z=>Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
         (fun r=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (F z r))) (hF z).1)
      (fun z=>Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
         (fun r=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (F z r))) (hF z).1)
      x y
  have hprod' : (∑ v:I,period shift (actPhase φ F) x v * period shift (actPhase φ F) v y)=period shift (actPhase φ (coverMul shift F F)) x y:=hprod
  rw [←hprod',phase_one_cover φ hφ0]
  have ho:=congrFun (congrFun (period_one (A:=A) shift hs0) x) y
  change period shift oneCover x y=(1:Matrix I I A) x y at ho
  rw [ho,pow_two,Matrix.sub_apply,Matrix.mul_apply]

end XuGap.ActualStationaryCoverDefectRead948
end
#print axioms XuGap.ActualStationaryCoverDefectRead948.phase_defect_read
