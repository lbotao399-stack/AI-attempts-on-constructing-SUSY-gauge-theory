import XuGap.ActualStationaryCoverSignRead948

/-! The finite character matrix series is absolutely convergent
in each COp entry at the unflattened true cover rate. -/
noncomputable section
namespace XuGap.ActualStationaryCoverSignSummable948
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverTaylor948
open XuGap.ActualStationaryCoverTaylorRead948
open XuGap.ActualStationaryCoverSignRead948
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverGenericCharacter948
open XuGap.ActualStationaryCoverCharacterPowers948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]
set_option maxHeartbeats 1500000 in
theorem finite_char_tail_summable (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (hs0:∀x,shift x 0=x) (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (φ:I→L→ℂ) (hφ0:∀x,φ x 0=1)
    (hφ:∀x r s,φ x (r+s)=φ x r*φ (shift x r) s) (hφn:∀x r,‖φ x r‖=1)
    (E:I→L→A) (c:ℕ→ℂ) (hc:∀j,‖c j‖≤1)
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ<1) (hE:CoverBound w E ρ) (x y:I):
    Summable (fun j:ℕ=>c (j+1) • ((periodMat shift (actPhase φ E))^(j+1)) x y):=by
  have hg:Summable (fun j:ℕ=>ρ^(j+1)):=(summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ hρ1)
  apply Summable.of_norm_bounded _ hg
  intro j
  rw [←phase_period_pow w hw h0 ht shift hs0 hshift φ hφ0 hφ hφn E ρ hρ hE]
  rw [norm_smul]
  have hP:=powCover_bound w hw h0 ht shift E ρ hρ hE (j+1)
  have hP':CoverBound w (actPhase φ (powCover shift E (j+1))) (ρ^(j+1)):=by
    intro z
    simpa only [actPhase,norm_smul,hφn,one_mul] using hP z
  exact ((mul_le_mul_of_nonneg_right (hc (j+1)) (norm_nonneg _)).trans_eq (one_mul _)).trans
    (period_entry_bound w hw shift _ _ hP' x y)

end XuGap.ActualStationaryCoverSignSummable948
end
#print axioms XuGap.ActualStationaryCoverSignSummable948.finite_char_tail_summable
