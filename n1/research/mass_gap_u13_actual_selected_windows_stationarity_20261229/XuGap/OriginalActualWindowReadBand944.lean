import XuGap.OriginalActualWindowFullRead944
import XuGap.OriginalSelectedCovariancePositive944

/-! Actual mean and selected covariance band from the same literal
whole selected column assemble and true original full Gram. The
full inverse remains only an estimate; actual covariance uses R. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open scoped Matrix BigOperators
open XuGap.Sprint19
variable {I G R:Type*} [Fintype G] [DecidableEq G] [Fintype R]

theorem originalActualReadMean944 (w:Windows I G) (A:Rows G R)
    (O:G→Finset G) (h:∀ y,y∈O y) (hO:∀ i,O (w.loc i)=w.patch i) (i:I):
    w.mean A i= -((originalActualFullWindow944 w A O h)ᴴ*ᵥoriginalActualFullSource944 w A) (w.loc i):=by
  unfold Windows.mean
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,star_trivial]
  congr 1
  let f:G→ℝ:=fun x=>w.entry A i x*originalActualFullSource944 w A x
  have he(x:G):originalActualFullWindow944 w A O h x (w.loc i)*originalActualFullSource944 w A x=f x:=by
    rw [←originalActualReadEntry944 w A O h hO i x]
  simp_rw [he]
  have hs:(∑ x:G,f x)=∑ x∈w.patch i,f x:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    unfold f
    simp [Windows.entry,hx]
  rw [hs]
  rw [Finset.sum_subtype (w.patch i) (fun _=>Iff.rfl) f]
  apply Finset.sum_congr rfl
  intro x _
  simp [f,Windows.entry,x.property,originalActualPrincipalSource944]

variable [Fintype I] [DecidableEq I]

theorem originalActualReadCovarianceBand944 (w:Windows I G) (A:Rows G R)
    (O:G→Finset G) (h:∀ y,y∈O y) (hO:∀ i,O (w.loc i)=w.patch i)
    {k K:ℝ} (hk:0<k)
    (hD:(originalActualFullPrecision944 w A).PosDef)
    (hlo:((originalActualFullPrecision944 w A)⁻¹-k • (1:Matrix G G ℝ)).PosSemidef)
    (hhi:(K • (1:Matrix G G ℝ)-(originalActualFullPrecision944 w A)⁻¹).PosSemidef)
    (hr:∀ i,∑ j,|((1/2:ℝ) • ((originalActualFullWindow944 w A O h)+(originalActualFullWindow944 w A O h)ᴴ)-
      (originalActualFullPrecision944 w A)⁻¹) i j|≤k/2)
    (hc:∀ j,∑ i,|((1/2:ℝ) • ((originalActualFullWindow944 w A O h)+(originalActualFullWindow944 w A O h)ᴴ)-
      (originalActualFullPrecision944 w A)⁻¹) i j|≤k/2):
    (w.cov A).PosDef ∧
      (w.cov A-(k/2) • (1:Matrix I I ℝ)).PosSemidef ∧
      ((K+k/2) • (1:Matrix I I ℝ)-w.cov A).PosSemidef:=by
  let Q:=originalActualFullWindow944 w A O h
  let C:Matrix G G ℝ:=(1/2:ℝ) • (Q+Qᴴ)
  have H:=originalSelectedCovariancePositive944 (originalActualFullPrecision944 w A) Q hD hk hlo hhi hr hc
  change C.PosDef ∧ (C-(k/2) • (1:Matrix G G ℝ)).PosSemidef ∧
    ((K+k/2) • (1:Matrix G G ℝ)-C).PosSemidef at H
  have hread:w.cov A=C.submatrix w.loc w.loc:=originalActualReadCov944 w A O h hO
  have hl:=H.2.1
  have hu:=H.2.2
  have hL:(w.cov A-(k/2) • (1:Matrix I I ℝ)).PosSemidef:=by
    have hh:=hl.submatrix w.loc
    have he:(C-(k/2) • (1:Matrix G G ℝ)).submatrix w.loc w.loc=
      w.cov A-(k/2) • (1:Matrix I I ℝ):=by
      ext i j
      rw [hread]
      simp [Matrix.submatrix_apply,Matrix.one_apply,w.loc.injective.eq_iff]
    rwa [he] at hh
  have hU:((K+k/2) • (1:Matrix I I ℝ)-w.cov A).PosSemidef:=by
    have hh:=hu.submatrix w.loc
    have he:((K+k/2) • (1:Matrix G G ℝ)-C).submatrix w.loc w.loc=
      (K+k/2) • (1:Matrix I I ℝ)-w.cov A:=by
      ext i j
      rw [hread]
      simp [Matrix.submatrix_apply,Matrix.one_apply,w.loc.injective.eq_iff]
    rwa [he] at hh
  have hP:((k/2) • (1:Matrix I I ℝ)).PosDef:=by
    rw [←Matrix.diagonal_one,←Matrix.diagonal_smul]
    exact Matrix.posDef_diagonal_iff.mpr (fun _=>by simpa using (show 0<k/2 from by positivity))
  have hh:=hP.add_posSemidef hL
  rw [add_sub_cancel] at hh
  exact ⟨hh,hL,hU⟩

#print axioms originalActualReadMean944
#print axioms originalActualReadCovarianceBand944
end XuGap.MagneticGrid
