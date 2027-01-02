import ActualOldNativeSelectedCovarianceRowPrice432
import ActualOldNativeGaussianDiagonalHalfReserve432
import ActualOldNativeGaussianComplexPhysicalUsed432
/-! Exact actual selected/used original Gaussian diagonal hit moment.
Same physical Win.cov A, true used principal C[S,S], real comparison
s=y/Re β; bound inherited from actual weighted own-window Rtilde.
No ambient-dimensional price; the scalar hit reserve remains explicit. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {I G R:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
theorem actualOldNativeSelectedUsedGaussianMoment432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)(hC:(w.cov A).PosDef)
    (d:G→G→ℝ)(σ K:ℝ)(hσ:0≤σ)(hK:0<K)(hd:∀i j,0≤d i j)(hsym:∀i j,d i j=d j i)
    (hR:actualOldNativeWeightBoth432 d σ (actualRtilde (fullSelectedGram w A) O 0) K)
    (S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(hit:S→ℝ)(p:ℝ)(hp:0≤p)(hHit0:∀i,0≤hit i)
    (hHit:∀i,4*p*hit i*((y/β.re)*K)≤1):
    let D:=(w.cov A).submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    let s:=y/β.re
    (∫z,Real.exp (p*(∑i:S,hit i*(z i)^2)) ∂originalGaussianMeasure944 ((s•D)⁻¹))≤
      Real.exp (2*p*(s*K)*(∑i:S,hit i)):=by
  intro D s
  let e:S↪I:=⟨Subtype.val,Subtype.val_injective⟩
  have hD:D.PosDef:=hC.submatrix e.injective
  have hs:0<s:=div_pos hy hβ
  obtain ⟨hR0,hCol0⟩:=actualOldNativeSelectedCovarianceRowPrice432 w A O hO d σ K hσ hd hsym hR
  obtain ⟨hR1,hCol1⟩:=actualOldNativeSubmatrixRowPrice432 (w.cov A) K e hR0 hCol0
  have hR2(i:S):∑j:S,|(s•D) i j|≤s*K:=by
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hR1 i) hs.le
  have hCol2(j:S):∑i:S,|(s•D) i j|≤s*K:=by
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCol1 j) hs.le
  exact actualOldNativeGaussianDiagonalMomentRowCap432 (s•D) (hD.smul hs) (s*K) (mul_pos hs hK)
    hR2 hCol2 hit p hp hHit0 hHit
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedUsedGaussianMoment432
