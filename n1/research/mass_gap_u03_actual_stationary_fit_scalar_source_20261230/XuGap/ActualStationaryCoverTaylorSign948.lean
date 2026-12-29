import XuGap.ActualStationaryCoverTaylor948
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! True common lifted sign series F⋆(1+Tail(E)), with the
unperiodized defect estimate before any character is chosen.
Original coefficients supplied explicitly, and no extra color
flattening factor enters the cover norm. -/
noncomputable section
namespace XuGap.ActualStationaryCoverTaylorSign948
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPowers948
open XuGap.ActualStationaryCoverTaylor948
variable {I L A:Type*} [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]

def coverAdd(F G:I→L→A):I→L→A:=fun x r=>F x r+G x r

omit [AddCommGroup L] [DecidableEq L] [NormedAlgebra ℂ A] [NormOneClass A] in
theorem cover_add_bound (w:L→ℝ) (hw:∀r,1≤w r) (F G:I→L→A) (C D:ℝ)
    (hF:CoverBound w F C) (hG:CoverBound w G D):
    CoverBound w (coverAdd F G) (C+D):=by
  intro x
  have hp(r:L):w r*‖coverAdd F G x r‖≤w r*‖F x r‖+w r*‖G x r‖:=by
    unfold coverAdd
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (zero_le_one.trans (hw r))
  have hS:= (hF x).1.add (hG x).1
  have hs:=Summable.of_nonneg_of_le (fun r=>mul_nonneg (zero_le_one.trans (hw r)) (norm_nonneg _)) hp hS
  refine ⟨hs,?_⟩
  exact (hs.tsum_le_tsum hp hS).trans (by rw [(hF x).1.tsum_add (hG x).1];exact add_le_add (hF x).2 (hG x).2)

def coverSignTaylor (shift:I→L→I) (F E:I→L→A) (c:ℕ→ℂ):I→L→A:=
  coverMul shift F (coverAdd oneCover (coverTaylor shift E c))

theorem cover_sign_bound (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (F E:I→L→A) (C ρ:ℝ) (_hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hF:CoverBound w F C) (hE:CoverBound w E ρ)
    (c:ℕ→ℂ) (hc:∀j,‖c j‖≤1):
    CoverBound w (coverSignTaylor shift F E c) (C/(1-ρ)):=by
  have hT:=cover_taylor_bound w hw h0 ht shift E c hc ρ hρ hρ1 hE
  have hU:=cover_add_bound w hw oneCover _ 1 (ρ/(1-ρ)) (oneCover_bound w h0) hT
  have hB:=cover_mul_bound w hw ht shift F _ C (1+ρ/(1-ρ))
    (add_nonneg zero_le_one (div_nonneg hρ (sub_nonneg.mpr hρ1.le))) hF hU
  have he:C*(1+ρ/(1-ρ))=C/(1-ρ):=by field_simp [ne_of_gt (sub_pos.mpr hρ1)]
  rw [he] at hB
  exact hB

end XuGap.ActualStationaryCoverTaylorSign948
end
#print axioms XuGap.ActualStationaryCoverTaylorSign948.cover_add_bound
#print axioms XuGap.ActualStationaryCoverTaylorSign948.cover_sign_bound
