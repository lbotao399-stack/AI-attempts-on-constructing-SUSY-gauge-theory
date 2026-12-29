import XuGap.ActualStationaryCoverFlatten948
import XuGap.ActualStationaryCoverSignSummable948

/-! Original COp matrix flattening gives the genuine old scalar
entrywise sign series, not an independently registered matrix. -/
noncomputable section
namespace XuGap.ActualStationaryCoverFlattenSign948
open scoped BigOperators Matrix
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticWeightedSign
open XuGap.ActualStationaryCoverFlatten948
variable {n:ℕ} [NeZero n]

omit [NeZero n] in
theorem flatten_add (B C:Matrix (Site n) (Site n) COp):
    flatten (B+C)=flatten B+flatten C:=by
  ext a b
  exact colorEntry_add _ _ _ _

omit [NeZero n] in
theorem flatten_smul (c:ℂ) (B:Matrix (Site n) (Site n) COp):
    flatten (c • B)=c • flatten B:=by
  ext a b
  exact (entryLM a.2 b.2).map_smul c (B a.1 b.1)

theorem flatten_mat_mul (B C:Matrix (Site n) (Site n) COp):
    flatten (B*C)=flatten B*flatten C:=flatten_mul B C

theorem flatten_mat_one:
    flatten (1:Matrix (Site n) (Site n) COp)=1:=flatten_one

theorem flatten_defect (B:Matrix (Site n) (Site n) COp):
    flatten (B^2-1)=flatten B*flatten B-1:=by
  rw [show B^2=B*B by simp [pow_two]]
  exact (flatten_sub (B*B) (1:Matrix (Site n) (Site n) COp)).trans (by rw [flatten_mat_mul,flatten_mat_one])

theorem flatten_sign_tail (B:Matrix (Site n) (Site n) COp)
    (hB:∀ x y : Site n, Summable (fun j:ℕ => (signCoeff (j+1):ℂ) • (((B^2-1)^(j+1)):Matrix (Site n) (Site n) COp) x y)):
    flatten (Matrix.of (fun x y=>∑'j:ℕ,(signCoeff (j+1):ℂ) • (((B^2-1)^(j+1)):Matrix (Site n) (Site n) COp) x y))=
      weightedSignTail (flatten B*flatten B-1):=by
  ext a b
  rw [show flatten (Matrix.of (fun x y=>∑'j:ℕ,(signCoeff (j+1):ℂ) • (((B^2-1)^(j+1)):Matrix (Site n) (Site n) COp) x y)) a b=
      ∑'j:ℕ,flatten ((signCoeff (j+1):ℂ) • (B^2-1)^(j+1)) a b by
        exact congrFun (congrFun (flatten_tsum _ hB) a) b]
  unfold weightedSignTail
  apply tsum_congr
  intro j
  rw [flatten_smul,flatten_pow,flatten_defect]
  rfl

theorem flatten_sign_series (B:Matrix (Site n) (Site n) COp)
    (hB:∀ x y : Site n, Summable (fun j:ℕ => (signCoeff (j+1):ℂ) • (((B^2-1)^(j+1)):Matrix (Site n) (Site n) COp) x y)):
    flatten (B*(1+Matrix.of (fun x y=>∑'j:ℕ,(signCoeff (j+1):ℂ) • (((B^2-1)^(j+1)):Matrix (Site n) (Site n) COp) x y)))=
      flatten B*(1+weightedSignTail (flatten B*flatten B-1)):=by
  rw [flatten_mat_mul,flatten_add,flatten_mat_one,flatten_sign_tail B hB]

end XuGap.ActualStationaryCoverFlattenSign948
end
#print axioms XuGap.ActualStationaryCoverFlattenSign948.flatten_sign_series
