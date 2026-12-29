import XuGap.OriginalRNClosureReadNorm851
import XuGap.ActualCommonRNNormWardBand
namespace XuGap
noncomputable section
open Filter Topology
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:UnitResolution H} (A C:ActualRNFullFieldRegister S)

omit [CompleteSpace H] in
theorem originalRNFieldProduct_normSummable851 (j:ℕ):
    Summable fun k=>‖A.cols k*S.band k*C.cols j‖:=by
  let r:=A.m+2
  let K:=A.K*C.L r*(1+(j:ℝ))^(C.M r)
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (square_weight_sum.mul_left K)
  intro k
  have h1:‖S.band k*C.cols j‖≤C.L r*(1+(j:ℝ))^(C.M r)/(1+(k:ℝ))^r:=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact C.Lbound r j k
  rw [mul_assoc]
  refine (norm_mul_le _ _).trans ((mul_le_mul (A.Kbound k) h1 (norm_nonneg _) (mul_nonneg A.Knonneg (by positivity))).trans_eq ?_)
  dsimp [K,r]
  rw [pow_add]
  field_simp
  ring

def originalRNFieldProduct851 (j:ℕ):H→L[ℂ]H:=
  ∑' k,A.cols k*S.band k*C.cols j

theorem originalRNFieldProduct_onBand851 (hC:∀ j,C.cols j*S.band j=C.cols j) (j:ℕ) (v:H):
    originalRNFieldProduct851 A C j v=(A.act (C.act (⟨S.band j v,S.band_smooth j v⟩:S.smooth)):H):=by
  have hs:Summable (fun k=>A.cols k*S.band k*C.cols j):=
    (originalRNFieldProduct_normSummable851 A C j).of_norm
  unfold originalRNFieldProduct851
  rw [show (∑' k,A.cols k*S.band k*C.cols j) v=
    ∑' k,(A.cols k*S.band k*C.cols j) v from (ContinuousLinearMap.apply ℂ H v).map_tsum hs]
  have hCv:C.cols j (S.band j v)=C.cols j v:=
    congrArg (fun D:H→L[ℂ]H=>D v) (hC j)
  have hCx:(C.act (⟨S.band j v,S.band_smooth j v⟩:S.smooth):H)=C.cols j v:=
    (C.onBand j v).trans hCv
  change (∑' k,A.cols k (S.band k (C.cols j v)))=∑' k,A.cols k (S.band k (C.act (⟨S.band j v,S.band_smooth j v⟩:S.smooth)))
  rw [hCx]

theorem originalRNFieldProduct_local851 (hA:∀ j,A.cols j*S.band j=A.cols j)
    (hC:∀ j,C.cols j*S.band j=C.cols j) (e:ℂ)
    (hLoc:A.act*C.act=e•(C.act*A.act)) (j:ℕ):
    originalRNFieldProduct851 A C j=e•originalRNFieldProduct851 C A j:=by
  ext v
  rw [ContinuousLinearMap.smul_apply,originalRNFieldProduct_onBand851 A C hC,
    originalRNFieldProduct_onBand851 C A hA]
  exact congrArg (fun F:Module.End ℂ S.smooth=>(F (⟨S.band j v,S.band_smooth j v⟩:S.smooth):H)) hLoc

#print axioms originalRNFieldProduct_normSummable851
#print axioms originalRNFieldProduct_onBand851
#print axioms originalRNFieldProduct_local851
end
end XuGap
