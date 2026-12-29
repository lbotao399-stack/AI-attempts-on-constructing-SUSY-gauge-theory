import XuGap.ActualNativeQuaternionicGraph

/-! The native real averaging does not change an already-real projected
stationary graph, even when its unprojected curvature roster was not averaged. -/
noncomputable section
namespace XuGap.ActualStationaryGraphReality948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeSpectralReality
open XuGap.ActualMagneticGraphProjector
variable {n : ℕ} [NeZero n]
local notation "J" => jMatrix n
abbrev M (n : ℕ) [NeZero n] := Matrix (FullIndex n) (FullIndex n) ℂ

omit [NeZero n] in
@[simp] theorem sign_rev (i : FullIndex n) : jSign (jRev i) = -jSign i := by
  simp only [jSign,jRev,ActualNativeQOperatorReality.spinSign_rev,Complex.ofReal_neg]

omit [NeZero n] in
@[simp] theorem sign_sq (i : FullIndex n) : jSign i * jSign i = 1 :=
  ActualNativeBandSpinReality.spinSign_sq i.2.2

theorem nativeJ_sq : J*J = -(1 : M n) := by
  ext i j
  rw [jMatrix_apply_mul]
  by_cases h : i=j
  · subst j
    simp [jMatrix,jRev_rev,Matrix.one_apply]
  · simp [jMatrix,jRev_rev,Matrix.one_apply,h]

def spinTransform (G : M n) : M n := J * G.map star * (-J)

theorem transform_entries (G : M n) (i j : FullIndex n) :
    spinTransform G i j = jSign i * star (G (jRev i) (jRev j)) * jSign j := by
  unfold spinTransform
  rw [mul_neg,Matrix.neg_apply,mul_jMatrix_apply,jMatrix_apply_mul,Matrix.map_apply,sign_rev]
  ring

def spinAverage (G : M n) : M n := (2:ℂ)⁻¹ • (G + spinTransform G)

theorem average_entries (G : M n) (i j : FullIndex n) :
    spinAverage G i j = (G i j + jSign i * star (G (jRev i) (jRev j)) * jSign j)/2 := by
  simp only [spinAverage,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,transform_entries]
  ring

theorem transform_fixed (G : M n) (h : jReal J G) : spinTransform G = G := by
  unfold spinTransform
  rw [←show G*J=J*G.map star from h, mul_assoc, mul_neg,nativeJ_sq,neg_neg,mul_one]

theorem transform_mul (A B : M n) : spinTransform (A*B) = spinTransform A * spinTransform B := by
  have h : (-J)*J=1 := by rw [neg_mul,nativeJ_sq,neg_neg]
  unfold spinTransform
  rw [mapStar_mul]
  calc
    _ = J*A.map star*((-J)*J)*B.map star*(-J) := by rw [h,mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

theorem average_graph (H G : M n) (hH : jReal J H) (hC : jReal J (graphC H G)) :
    graphC H (spinAverage G) = graphC H G := by
  have hE := transform_fixed (1-H) (jReal_sub J _ _ (jReal_one J) hH)
  have hP := transform_fixed H hH
  have h : graphC H (spinTransform G) = graphC H G := by
    calc
      _ = spinTransform (graphC H G) := by
        unfold graphC
        rw [transform_mul,transform_mul,hE,hP]
      _ = _ := transform_fixed _ hC
  unfold spinAverage
  unfold graphC at h ⊢
  rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,h,←two_smul ℂ]
  rw [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

end XuGap.ActualStationaryGraphReality948
end

#print axioms XuGap.ActualStationaryGraphReality948.nativeJ_sq
#print axioms XuGap.ActualStationaryGraphReality948.average_entries
#print axioms XuGap.ActualStationaryGraphReality948.transform_fixed
#print axioms XuGap.ActualStationaryGraphReality948.transform_mul
#print axioms XuGap.ActualStationaryGraphReality948.average_graph
