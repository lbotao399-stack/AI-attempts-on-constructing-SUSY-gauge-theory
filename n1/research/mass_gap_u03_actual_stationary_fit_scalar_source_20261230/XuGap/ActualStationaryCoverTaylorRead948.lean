import XuGap.ActualStationaryCoverTaylor948
import XuGap.ActualStationaryCoverCharacterPowers948
import XuGap.ActualStationaryCoverPeriodSeries948

/-! Every actual character receives the same absolutely summed
common lifted Taylor series, with its original coefficients.
This yields the true finite matrix Taylor evaluation, not a
separately periodized formal square or reordered fit. -/
noncomputable section
namespace XuGap.ActualStationaryCoverTaylorRead948
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverGenericCharacter948
open XuGap.ActualStationaryCoverCharacterPowers948
open XuGap.ActualStationaryCoverTaylor948
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverPeriodSeries948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [Fintype I] [AddCommGroup L] [DecidableEq L] [NormOneClass A] [CompleteSpace A] in
theorem period_smul (shift:I→L→I) (F:I→L→A) (c:ℂ) (x y:I):
    period shift (fun z r=>c • F z r) x y=c • period shift F x y:=by
  unfold period
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro r
  split <;> simp

set_option maxHeartbeats 1600000 in
theorem phase_taylor_read (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (hs0:∀x,shift x 0=x) (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (φ:I→L→ℂ) (hφ0:∀x,φ x 0=1)
    (hφ:∀x r s,φ x (r+s)=φ x r*φ (shift x r) s)
    (hφn:∀x r,‖φ x r‖=1)
    (E:I→L→A) (c:ℕ→ℂ) (hc:∀j,‖c j‖≤1)
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) (hE:CoverBound w E ρ) (x y:I):
    periodMat shift (actPhase φ (coverTaylor shift E c)) x y=
      ∑'j:ℕ,c (j+1) • ((periodMat shift (actPhase φ E))^(j+1)) x y:=by
  let H(j:ℕ):I→L→A:=actPhase φ (seriesTerm shift E c j)
  have hH(j:ℕ)(z:I):
      Summable (fun r:L=>‖H j z r‖) ∧ (∑'r:L,‖H j z r‖)≤ρ^(j+1):=by
    have hP:=term_bound w hw h0 ht shift E c hc ρ hρ hE j z
    have hh(r:L):‖H j z r‖≤w r*‖seriesTerm shift E c j z r‖:=by
      unfold H actPhase
      rw [norm_smul,hφn,one_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (seriesTerm shift E c j z r))
    have hs:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hh hP.1
    exact ⟨hs,(hs.tsum_le_tsum hh hP.1).trans hP.2⟩
  have hgt:Summable (fun j:ℕ=>ρ^(j+1)):=(summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ hρ1)
  have hcomp:actPhase φ (coverTaylor shift E c)=(fun z r=>∑'j:ℕ,H j z r):=by
    funext z r
    unfold actPhase coverTaylor H
    rw [←tsum_const_smul'']
    rfl
  change period shift (actPhase φ (coverTaylor shift E c)) x y=_
  rw [hcomp,period_series shift H _ hgt hH]
  apply tsum_congr
  intro j
  have hHj:H j=(fun z r=>c (j+1) • actPhase φ (powCover shift E (j+1)) z r):=by
    funext z r
    unfold H seriesTerm actPhase
    rw [smul_smul,smul_smul,mul_comm]
  rw [hHj,period_smul]
  change c (j+1) • periodMat shift (actPhase φ (powCover shift E (j+1))) x y=_
  rw [phase_period_pow w hw h0 ht shift hs0 hshift φ hφ0 hφ hφn E ρ hρ hE]

end XuGap.ActualStationaryCoverTaylorRead948
end
#print axioms XuGap.ActualStationaryCoverTaylorRead948.phase_taylor_read
