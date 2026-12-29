import XuGap.ActualStationaryCoverProduct948
import XuGap.ActualStationaryCoverPeriodization948
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Positivity

/-! Powers of the true common lifted kernel, prior to any
character or finite period. The original row budget multiplies
at each ordered factor. -/
noncomputable section
namespace XuGap.ActualStationaryCoverPowers948
open scoped BigOperators
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverPeriodization948
variable {I L A:Type*} [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [NormOneClass A]

def oneCover (_x:I) (r:L):A:=if r=0 then 1 else 0

def powCover (shift:I→L→I) (F:I→L→A):ℕ→I→L→A
  | 0=>oneCover
  | j+1=>coverMul shift F (powCover shift F j)

theorem oneCover_bound (w:L→ℝ) (h0:w 0=1):
    CoverBound w (oneCover:I→L→A) 1:=by
  intro x
  have h(r:L):w r*‖oneCover (A:=A) x r‖=if r=0 then (1:ℝ) else 0:=by
    split_ifs with hr
    · subst r; simp [oneCover,h0]
    · simp [oneCover,hr]
  simp_rw [h]
  simp
  exact summable_of_ne_finset_zero (s:={0}) (by intro r hr; simp at hr; simp [hr])

theorem powCover_bound (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I) (F:I→L→A)
    (C:ℝ) (hC:0≤C) (hF:CoverBound w F C) (j:ℕ):
    CoverBound w (powCover shift F j) (C^j):=by
  induction j with
  | zero=>simpa [powCover] using (oneCover_bound (I:=I) (A:=A) w h0)
  | succ j ih=>
    rw [pow_succ',powCover]
    exact cover_mul_bound w hw ht shift F _ C (C^j) (pow_nonneg hC j) hF ih

variable [Fintype I] [DecidableEq I] [CompleteSpace A]

def periodMat (shift:I→L→I) (F:I→L→A):Matrix I I A:=
  fun x y=>period shift F x y

omit [NormOneClass A] [Fintype I] [CompleteSpace A] in
theorem period_one (shift:I→L→I) (hzero:∀x,shift x 0=x):
    periodMat shift (oneCover:I→L→A)=1:=by
  ext x y
  unfold periodMat period oneCover
  rw [tsum_eq_single 0]
  · simp [hzero,Matrix.one_apply]
  · intro r hr; simp [hr]

set_option maxHeartbeats 1000000 in
theorem period_pow (w:L→ℝ) (hw:∀r,1≤w r) (h0:w 0=1)
    (ht:∀r s,w (r+s)≤w r*w s) (shift:I→L→I)
    (hzero:∀x,shift x 0=x) (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (F:I→L→A) (C:ℝ) (hC:0≤C) (hF:CoverBound w F C) (j:ℕ):
    periodMat shift (powCover shift F j)=(periodMat shift F)^j:=by
  induction j with
  | zero=>simpa [powCover] using (period_one (A:=A) shift hzero)
  | succ j ih=>
    rw [pow_succ',powCover,←ih]
    ext x y
    have hs(H:I→L→A)(D:ℝ)(hH:CoverBound w H D)(z:I):
        Summable (fun r:L=>‖H z r‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
        (fun r=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw r) (norm_nonneg (H z r)))
        (hH z).1
    exact (period_product shift hshift F (powCover shift F j)
      (hs F C hF) (hs _ _ (powCover_bound w hw h0 ht shift F C hC hF j)) x y).symm

end XuGap.ActualStationaryCoverPowers948
end
#print axioms XuGap.ActualStationaryCoverPowers948.powCover_bound
#print axioms XuGap.ActualStationaryCoverPowers948.period_pow
