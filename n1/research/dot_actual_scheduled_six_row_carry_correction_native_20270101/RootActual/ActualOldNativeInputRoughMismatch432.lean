import OriginalActualPhysicalRowInputCore851
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Actual compact original physical row crude mismatch.  This is valid
on any physical cut field, including arbitrary rough links; no weak
local source or predictor expansion is used. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
open Matrix
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]
variable {n m:ℕ} [NeZero n] [NeZero m]

theorem actualOldNativeCompactCurvatureUnit432 (U:SU2)(a:Fin 3):
    |curvature U a|≤1 := by
  have h:(curvature U a)^2≤∑c:Fin 3,(curvature U c)^2 :=
    Finset.single_le_sum (fun c _=>sq_nonneg (curvature U c)) (Finset.mem_univ a)
  rw [curvature_sq] at h
  have h':(curvature U a)^2≤1^2:=by nlinarith [sq_nonneg (fundamental U 0 0).re]
  exact abs_le_of_sq_le_sq h' (by norm_num)

theorem actualOldNativeCompactMatrixRowUnit432 {I J:Type}[Fintype J]
    (A:Matrix I J ℝ)(f:J→ℝ)(hf:∀j,|f j|≤1)(i:I):
    |(A*ᵥ f) i|≤∑j:J,|A i j| := by
  change |∑j:J,A i j*f j|≤_
  calc
    _≤∑j:J,|A i j*f j|:=Finset.abs_sum_le_sum_abs _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hf j) (abs_nonneg (A i j))

theorem actualOldNativeInputRoughE432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (Ke:ℝ)(hKe:0≤Ke)(he:∀i:F×Fin 3,(∑j:F×Fin 3,|X.ell i j|)≤Ke)
    (p:InputRow F B):
    |eAll X.eval p|≤Real.sqrt X.cd+Ke+Real.sqrt X.κ := by
  cases p with
  | inl f =>
    by_cases hh:f.2.1=0
    · change |if f.2.1=0 then Real.sqrt X.cd*faceK X.U (X.fx f.1)
           (X.fμ f.1) (X.fν f.1) f.2.2
        else (X.ell*ᵥ(fun q:F×Fin 3=>faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2))
          (f.1,f.2.2)|≤_
      rw [if_pos hh,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hk:|faceK X.U (X.fx f.1) (X.fμ f.1) (X.fν f.1) f.2.2|≤1 :=
        actualOldNativeCompactCurvatureUnit432 _ _
      have h:=mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg X.cd)
      nlinarith [Real.sqrt_nonneg X.κ]
    · change |if f.2.1=0 then Real.sqrt X.cd*faceK X.U (X.fx f.1)
           (X.fμ f.1) (X.fν f.1) f.2.2
        else (X.ell*ᵥ(fun q:F×Fin 3=>faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2))
          (f.1,f.2.2)|≤_
      rw [if_neg hh]
      have hh0:=actualOldNativeCompactMatrixRowUnit432 X.ell
        (fun q:F×Fin 3=>faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2)
        (fun q=>actualOldNativeCompactCurvatureUnit432 _ _) (f.1,f.2.2)
      exact hh0.trans ((he (f.1,f.2.2)).trans (by linarith [Real.sqrt_nonneg X.cd,Real.sqrt_nonneg X.κ]))
  | inr b =>
    change |Real.sqrt X.κ*curvature (X.noiseGroup b.1) b.2|≤_
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have h:=mul_le_mul_of_nonneg_left (actualOldNativeCompactCurvatureUnit432 (X.noiseGroup b.1) b.2)
      (Real.sqrt_nonneg X.κ)
    nlinarith [Real.sqrt_nonneg X.cd]

theorem actualOldNativeInputRoughCoarse432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (Kc:ℝ)(hKc:0≤Kc)(hc:∀i:C×Fin 3,(∑j:C×Fin 3,|X.ellc i j|)≤Kc)
    (q:CC C):
    |X.eval.coarse q|≤Real.sqrt X.cdc+Kc := by
  change |if q.2.1=0 then Real.sqrt X.cdc*faceK X.V (X.cx q.1)
      (X.cμ q.1) (X.cν q.1) q.2.2
    else (X.ellc*ᵥ(fun j:C×Fin 3=>faceK X.V (X.cx j.1) (X.cμ j.1) (X.cν j.1) j.2))
      (q.1,q.2.2)|≤_
  by_cases hq:q.2.1=0
  · rw [if_pos hq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have h:=mul_le_mul_of_nonneg_left (actualOldNativeCompactCurvatureUnit432 (X.coarseGroup q.1) q.2.2)
      (Real.sqrt_nonneg X.cdc)
    change Real.sqrt X.cdc* |faceK X.V (X.cx q.1) (X.cμ q.1) (X.cν q.1) q.2.2|≤_ at h
    nlinarith
  · rw [if_neg hq]
    have h:=actualOldNativeCompactMatrixRowUnit432 X.ellc
      (fun j:C×Fin 3=>faceK X.V (X.cx j.1) (X.cμ j.1) (X.cν j.1) j.2)
      (fun j=>actualOldNativeCompactCurvatureUnit432 _ _) (q.1,q.2.2)
    exact h.trans ((hc (q.1,q.2.2)).trans (by linarith [Real.sqrt_nonneg X.cdc]))

theorem actualOldNativeInputRoughMismatch432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (Ke Kc C0:ℝ)(hKe:0≤Ke)(hKc:0≤Kc)
    (he:∀i:F×Fin 3,(∑j:F×Fin 3,|X.ell i j|)≤Ke)
    (hc:∀i:C×Fin 3,(∑j:C×Fin 3,|X.ellc i j|)≤Kc)
    (q:CC C)(hcol:(∑p:InputRow F B,|X.M p q|)≤C0):
    |(X.Mᵀ*ᵥeAll X.eval) q-X.eval.coarse q|
      ≤ C0*(Real.sqrt X.cd+Ke+Real.sqrt X.κ)+(Real.sqrt X.cdc+Kc) := by
  have hm:|(X.Mᵀ*ᵥeAll X.eval) q|≤C0*(Real.sqrt X.cd+Ke+Real.sqrt X.κ) := by
    change |∑p:InputRow F B,X.M p q*eAll X.eval p|≤_
    calc
      _≤∑p:InputRow F B,|X.M p q*eAll X.eval p|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p:InputRow F B,|X.M p q| *(Real.sqrt X.cd+Ke+Real.sqrt X.κ):=by
        apply Finset.sum_le_sum
        intro p hp
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (actualOldNativeInputRoughE432 X Ke hKe he p) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hcol (by positivity)
  exact (abs_sub _ _).trans (add_le_add hm (actualOldNativeInputRoughCoarse432 X Kc hKc hc q))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputRoughMismatch432
