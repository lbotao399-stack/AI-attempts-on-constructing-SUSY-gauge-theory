import XuGap.OriginalCommonSelectedAffine944

/-! Original A/P complete local window equality applies column by
column to the literal assembled non-symmetric R, then to the
selected common covariance and actual mean (10.19). The enlarged
row roster J is the union of complete required column supports,
not a newly fitted inverse. -/
namespace XuGap
open Matrix
open scoped Matrix
noncomputable section
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem originalCommonAssembledSelected944
    (RA RP:Matrix J I ℝ) (jA jP:J→ℝ) (embed:I↪J)
    (hcol:∀ i k,RA k i=RP k i) (hj:∀ k,jA k=jP k):
    let A := RA.submatrix embed id
    let P := RP.submatrix embed id
    (1/2:ℝ) • (A+Aᵀ)=(1/2:ℝ) • (P+Pᵀ) ∧
      -(RAᵀ*ᵥ jA)=-(RPᵀ*ᵥ jP) := by
  have hR:RA=RP:=by ext k i; exact hcol i k
  have hs:jA=jP:=funext hj
  rw [hR,hs]
  exact ⟨rfl,rfl⟩

#print axioms originalCommonAssembledSelected944
end
end XuGap
