import XuGap.ActualStationaryCoverTaylorRead948
import XuGap.ActualStationaryCoverTaylorSign948
import XuGap.ActualStationaryCoverDefectRead948

/-! The complete true common lifted sign Taylor operator reads
the literal finite character matrix sign series, with exact
same finite square defect and absolute entry convergence. -/
noncomputable section
namespace XuGap.ActualStationaryCoverSignRead948
open scoped BigOperators
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverTaylor948
open XuGap.ActualStationaryCoverTaylorSign948
open XuGap.ActualStationaryCoverTaylorRead948
open XuGap.ActualStationaryCoverDefectRead948
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverGenericCharacter948
open XuGap.ActualStationaryCoverCharacterPowers948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [Fintype I] [AddCommGroup L] [DecidableEq L] [NormedAlgebra ℂ A] [NormOneClass A] in
theorem period_add (shift:I→L→I) (F G:I→L→A)
    (hF:∀x,Summable (fun r:L=>‖F x r‖)) (hG:∀x,Summable (fun r:L=>‖G x r‖))
    (x y:I):
    period shift (fun z r=>F z r+G z r) x y=period shift F x y+period shift G x y:=by
  unfold period
  rw [←(Summable.of_norm (cut_summable shift F hF x y)).tsum_add
       (Summable.of_norm (cut_summable shift G hG x y))]
  apply tsum_congr
  intro r
  by_cases h:shift x r=y <;> simp [h]

omit [Fintype I] [AddCommGroup L] [DecidableEq L] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
theorem period_entry_bound (w:L→ℝ) (hw:∀r,1≤w r) (shift:I→L→I)
    (F:I→L→A) (C:ℝ) (hF:CoverBound w F C) (x y:I):
    ‖period shift F x y‖≤C:=by
  have hf(r:L):‖if shift x r=y then F x r else 0‖≤w r*‖F x r‖:=by
    split
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (F x r))
    · simpa only [norm_zero] using mul_nonneg (zero_le_one.trans (hw r)) (norm_nonneg (F x r))
  have hn:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hf (hF x).1
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hf (hF x).1).trans (hF x).2)

set_option maxHeartbeats 2000000 in
theorem phase_sign_read (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (hs0:∀x,shift x 0=x) (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (φ:I→L→ℂ) (hφ0:∀x,φ x 0=1)
    (hφ:∀x r s,φ x (r+s)=φ x r*φ (shift x r) s) (hφn:∀x r,‖φ x r‖=1)
    (F E:I→L→A) (C ρ:ℝ) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hF:CoverBound w F C) (hE:CoverBound w E ρ)
    (he:∀x r,E x r=coverMul shift F F x r-oneCover x r)
    (c:ℕ→ℂ) (hc:∀j,‖c j‖≤1):
    periodMat shift (actPhase φ (coverSignTaylor shift F E c))=
      (periodMat shift (actPhase φ F))*
        (1+(Matrix.of (fun x y=>∑'j:ℕ,c (j+1) •
          (((periodMat shift (actPhase φ F))^2-1)^(j+1) : Matrix I I A) x y))):=by
  let T:=coverTaylor shift E c
  let U:I→L→A:=coverAdd oneCover T
  have htB:CoverBound w T (ρ/(1-ρ)):=cover_taylor_bound w hw h0 ht shift E c hc ρ hρ hρ1 hE
  have hU:=cover_add_bound w hw oneCover T 1 (ρ/(1-ρ)) (oneCover_bound w h0) htB
  have hs(H:I→L→A)(D:ℝ)(hH:CoverBound w H D)(z:I):
      Summable (fun r:L=>‖H z r‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
      (fun r=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (H z r)))
      (hH z).1
  have hsφ(H:I→L→A)(D:ℝ)(hH:CoverBound w H D)(z:I):
      Summable (fun r:L=>‖actPhase φ H z r‖):=by
    simpa only [actPhase,norm_smul,hφn,one_mul] using hs H D hH z
  have hprod:periodMat shift (actPhase φ (coverSignTaylor shift F E c))=
      periodMat shift (actPhase φ F)*periodMat shift (actPhase φ U):=by
    ext x y
    exact (phase_period_product shift hshift φ hφ hφn F U (hs F C hF) (hs U _ hU) x y).symm
  have hD:=phase_defect_read w hw h0 ht shift hs0 hshift φ hφ0 hφ hφn F E C hC hF he
  have hUt:periodMat shift (actPhase φ U)=
      1+(Matrix.of (fun x y=>∑'j:ℕ,c (j+1) • (((periodMat shift (actPhase φ F))^2-1)^(j+1) : Matrix I I A) x y)):=by
    have hU':actPhase φ U=(fun z r=>actPhase φ oneCover z r+actPhase φ T z r):=by
      funext z r; simp [U,coverAdd,actPhase,smul_add]
    ext x y
    unfold periodMat
    rw [hU',period_add shift _ _ (hsφ _ _ (oneCover_bound w h0)) (hsφ _ _ htB),phase_one_cover φ hφ0]
    have ho:=congrFun (congrFun (period_one (A:=A) shift hs0) x) y
    change period shift oneCover x y=(1:Matrix I I A) x y at ho
    rw [ho,Matrix.add_apply,Matrix.of_apply]
    congr 1
    have hT:=phase_taylor_read w hw h0 ht shift hs0 hshift φ hφ0 hφ hφn E c hc ρ hρ hρ1 hE x y
    rw [hD] at hT
    exact hT
  rw [hprod,hUt]

end XuGap.ActualStationaryCoverSignRead948
end
#print axioms XuGap.ActualStationaryCoverSignRead948.phase_sign_read
