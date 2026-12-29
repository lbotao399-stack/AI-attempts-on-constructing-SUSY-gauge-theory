import XuGap.ActualStationaryCoverPowers948
import XuGap.ActualStationaryCoverGenericCharacter948

/-! Every true winding-character finite matrix receives the
same ordered lifted powers. There is no independently computed
or regrouped period-specific kernel. -/
noncomputable section
namespace XuGap.ActualStationaryCoverCharacterPowers948
open scoped BigOperators
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverGenericCharacter948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [Fintype I] [DecidableEq I] [NormOneClass A] [CompleteSpace A] in
theorem phase_one_cover (φ:I→L→ℂ) (h0:∀x,φ x 0=1):
    actPhase φ (oneCover:I→L→A)=oneCover:=by
  funext x r
  by_cases hr:r=0
  · subst r; simp [actPhase,oneCover,h0]
  · simp [actPhase,oneCover,hr]

set_option maxHeartbeats 1000000 in
theorem phase_period_pow (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (hs0:∀x,shift x 0=x) (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (φ:I→L→ℂ) (hφ0:∀x,φ x 0=1)
    (hφ:∀x r s,φ x (r+s)=φ x r*φ (shift x r) s)
    (hφn:∀x r,‖φ x r‖=1)
    (F:I→L→A) (C:ℝ) (hC:0≤C) (hF:CoverBound w F C) (j:ℕ):
    periodMat shift (actPhase φ (powCover shift F j))=
      (periodMat shift (actPhase φ F))^j:=by
  induction j with
  | zero=>
    rw [powCover,pow_zero,phase_one_cover φ hφ0,period_one shift hs0]
  | succ j ih=>
    rw [pow_succ',powCover,←ih]
    ext x y
    have hs(H:I→L→A)(D:ℝ)(hH:CoverBound w H D)(z:I):
        Summable (fun r:L=>‖H z r‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
        (fun r=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (H z r)))
        (hH z).1
    exact (phase_period_product shift hshift φ hφ hφn F (powCover shift F j)
      (hs F C hF) (hs _ _ (powCover_bound w hw h0 ht shift F C hC hF j)) x y).symm

end XuGap.ActualStationaryCoverCharacterPowers948
end
#print axioms XuGap.ActualStationaryCoverCharacterPowers948.phase_period_pow
