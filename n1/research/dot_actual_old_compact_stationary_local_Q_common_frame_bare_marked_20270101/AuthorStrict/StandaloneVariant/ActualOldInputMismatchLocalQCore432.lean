import OriginalActualPhysicalRowPriceBinding851
noncomputable section
namespace XuGap.ActualPhysicalRowPriceBinding851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualSixPhysicalRows851 ActualPhysicalRowsBuild851
open scoped Matrix BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
theorem actualOldInputMismatchLocalQCore432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (Q':B→SU2)(q:CC C)
    (hQ:∀p:BC B,X.M (.inr p) q≠0→X.Q p.1=Q' p.1):
    let Y:={X with Q:=Q'}
    (X.M.transpose *ᵥ eAll X.eval) q-X.eval.coarse q=
      (Y.M.transpose *ᵥ eAll Y.eval) q-Y.eval.coarse q:=by
  let Y:={X with Q:=Q'}
  have hsum:(∑p:InputRow F B,X.M p q*eAll X.eval p)=
      (∑p:InputRow F B,X.M p q*eAll Y.eval p):=by
    refine Finset.sum_congr rfl (fun p _=>?_ )
    cases p with
    | inl f=>rfl
    | inr p=>
      by_cases hp:X.M (.inr p) q=0
      · simp only [hp,zero_mul]
      · have he:=hQ p hp
        change X.M (.inr p) q*(Real.sqrt X.κ*curvature (X.V (X.bond p.1)*(X.Q p.1)⁻¹) p.2)=
          X.M (.inr p) q*(Real.sqrt X.κ*curvature (X.V (X.bond p.1)*(Q' p.1)⁻¹) p.2)
        rw [he]
  have hpull:(X.M.transpose *ᵥ eAll X.eval) q=(X.M.transpose *ᵥ eAll Y.eval) q:=hsum
  exact congrArg (fun a:ℝ=>a-X.eval.coarse q) hpull
end XuGap.ActualPhysicalRowPriceBinding851
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldInputMismatchLocalQCore432
