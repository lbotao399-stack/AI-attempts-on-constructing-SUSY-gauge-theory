import XuGap.ActualStationaryFramePredictor948
import XuGap.ActualStationaryTreePath948

/-! Native normalized frame path weights and actual connector composition.
A single wrapped predictor is assembled from the two true frame rows
and the transported connector, rather than an independently fitted Qr. -/
noncomputable section
namespace XuGap.ActualStationaryPredictorRow948
open scoped BigOperators
open XuGap.NativePTransitions947 XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryRootPath948
open XuGap.ActualStationaryFramePredictor948 XuGap.ActualStationaryTreePath948

def frameRow {I K : Type*} [Fintype I] [Fintype K] [Nonempty I]
    (R : PairRegister I K) (root i : I) : PredRow (I×K×K) (R.site root) (R.site i) where
  path t:=R.path root t.1 t.2.1++reversePath (R.path i t.1 t.2.2)
  endpoint t:=rooted_frame_endpoint R root i t.1 t.2.1 t.2.2
  weight t:=(Fintype.card I:ℝ)⁻¹*(R.weight root t.1 t.2.1*R.weight i t.1 t.2.2)
  norm:=by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,←Finset.mul_sum,R.norm,mul_one]
    simp_rw [R.norm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  positive t:=mul_nonneg (by positivity) (mul_nonneg (R.positive _ _ _) (R.positive _ _ _))

theorem frameRow_read {I K : Type*} [Fintype I] [Fintype K] [Nonempty I]
    (R : PairRegister I K) (root i : I) (A : LinkLog) :
    (frameRow R root i).read A=frameFirst R A i-frameFirst R A root := by
  rw [rooted_frame]
  unfold PredRow.read frameRow
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,mul_smul,←Finset.smul_sum]

def reverseRow {K : Type*} [Fintype K] {x y : Site} (R : PredRow K x y) : PredRow K y x where
  path k:=reversePath (R.path k)
  endpoint k:=by
    rw [disp_reverse]
    calc
      _=(x+displacement stepVector (R.path k)) + -displacement stepVector (R.path k) := congrArg (fun z=>z + -displacement stepVector (R.path k)) (R.endpoint k).symm
      _=x:=by abel
  weight:=R.weight
  norm:=R.norm
  positive:=R.positive

theorem reverseRow_read {K : Type*} [Fintype K] {x y : Site} (R : PredRow K x y) (A : LinkLog) :
    (reverseRow R).read A=-R.read A := by
  unfold PredRow.read reverseRow
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change R.weight k • (actualLogs A y (reversePath (R.path k))).sum = _
  have he := congrArg (fun z=>(actualLogs A z (reversePath (R.path k))).sum) (R.endpoint k).symm
  dsimp only at he
  rw [he,logs_reverse,smul_neg]

def composeRow {J K : Type*} [Fintype J] [Fintype K] {x y z : Site}
    (R : PredRow J x y) (S : PredRow K y z) : PredRow (J×K) x z where
  path t:=R.path t.1++S.path t.2
  endpoint t:=by rw [disp_append,←add_assoc,R.endpoint,S.endpoint]
  weight t:=R.weight t.1*S.weight t.2
  norm:=by rw [Fintype.sum_prod_type]; simp_rw [←Finset.mul_sum,S.norm,mul_one,R.norm]
  positive t:=mul_nonneg (R.positive _) (S.positive _)

theorem composeRow_read {J K : Type*} [Fintype J] [Fintype K] {x y z : Site}
    (R : PredRow J x y) (S : PredRow K y z) (A : LinkLog) :
    (composeRow R S).read A=R.read A+S.read A := by
  unfold PredRow.read composeRow
  rw [Fintype.sum_prod_type]
  simp_rw [logs_append,R.endpoint,smul_add,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_smul,←Finset.mul_sum,S.norm,mul_one]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Finset.sum_smul,←Finset.sum_mul,R.norm,one_mul]

end XuGap.ActualStationaryPredictorRow948
end
#print axioms XuGap.ActualStationaryPredictorRow948.frameRow_read
#print axioms XuGap.ActualStationaryPredictorRow948.reverseRow_read
#print axioms XuGap.ActualStationaryPredictorRow948.composeRow_read
