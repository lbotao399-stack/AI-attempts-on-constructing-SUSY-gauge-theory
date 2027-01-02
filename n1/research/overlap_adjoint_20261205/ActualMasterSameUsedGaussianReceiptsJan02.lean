import ActualChronologicalPhysicalHeldChart432
import ActualOldNativeSelectedCovarianceRowPrice432
import ActualOldNativeCanonicalCovarianceFromMixedRows432
import ActualOldNativeInverseAndOwnWindowCapsUnified432

/-! Exact original R0 used covariance receipt, from the same
whole physical selected row/own-window bank. Source-only
pending replay. C0 is a principal covariance times y/β.re,
not an inverse of a principal physical precision. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
  XuGap.ActualSelectedCovarianceDerived851
open scoped BigOperators Matrix
noncomputable section
variable {I G R:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]

theorem actualMasterSameUsedGaussianReceiptsJan02
    (w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (hCov:(w.cov A).PosDef)
    (d:G→G→ℝ)(σ K:ℝ)(hσ:0≤σ)(hK:0≤K)
    (hd:∀i j,0≤d i j)(hsym:∀i j,d i j=d j i)
    (hR:actualOldNativeWeightBoth432 d σ (actualRtilde (fullSelectedGram w A) O 0) K)
    (U:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(hβscale:y≤2*β.re):
    let D:=(w.cov A).submatrix (fun i:U=>i.val) (fun i:U=>i.val)
    let Q:=actualHeldLocalPrecision w A U y
    let C0:=(y/β.re)•D
    let Kc:=2*(K+1)
    Q.PosDef ∧ 0<Kc ∧ (β.re•Q)*C0=1 ∧
      (Kc•(1:Matrix U U ℝ)-C0).PosSemidef:=by
  classical
  intro D Q C0 Kc
  let e:U↪I:=⟨Subtype.val,Subtype.val_injective⟩
  have hSupply:=actualHeldLocalPrecision_supply w A U y hy hCov
  change D.PosDef ∧ Q.PosDef ∧ (y•Q)*D=1 at hSupply
  let s:=y/β.re
  have hs:0<s:=div_pos hy hβ
  have hs2:s≤2:=(div_le_iff₀ hβ).2 (by linarith)
  have hC0:C0.PosDef:=hSupply.1.smul hs
  obtain ⟨hRow,hCol⟩:=actualOldNativeSelectedCovarianceRowPrice432 w A O hO d σ K hσ hd hsym hR
  obtain ⟨hRowU,hColU⟩:=actualOldNativeSubmatrixRowPrice432 (w.cov A) K e hRow hCol
  have hRow0:rowCap C0 Kc:=by
    intro i
    change ∑j:U,|(s•D) i j|≤Kc
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hRowU i) hs.le).trans
      ((mul_le_mul_of_nonneg_right hs2 hK).trans (by dsimp [Kc];linarith))
  have hCol0:colCap C0 Kc:=by
    intro j
    change ∑i:U,|(s•D) i j|≤Kc
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hColU j) hs.le).trans
      ((mul_le_mul_of_nonneg_right hs2 hK).trans (by dsimp [Kc];linarith))
  have hScaled:β.re*s=y:=by dsimp [s];field_simp
  have hExact:(β.re•Q)*C0=1:=by
    change (β.re•Q)*(s•D)=1
    calc
      _=(β.re*s)•(Q*D):=by
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      _=(y•Q)*D:=by rw [hScaled,Matrix.smul_mul]
      _=1:=hSupply.2.2
  refine ⟨hSupply.2.1,by dsimp [Kc];linarith,hExact,?_⟩
  exact (actualSymmetricRowColBounds C0 Kc hC0.1 hRow0 hCol0).1

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualMasterSameUsedGaussianReceiptsJan02
