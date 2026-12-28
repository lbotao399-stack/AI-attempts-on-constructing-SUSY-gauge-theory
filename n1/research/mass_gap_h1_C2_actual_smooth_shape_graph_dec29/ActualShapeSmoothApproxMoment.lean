import XuGap.ActualShiftSeminormLipschitz
import XuGap.SmoothApproximation
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
variable {H M:Type*} [MeasurableSpace M] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
 {A:Module.End ℂ S.resolution.smooth}
 (hA:ActualSeminormRegular S A)
 (B:ℕ→Module.End ℂ S.resolution.smooth)
 (μ:Measure M) (φ:M→Momentum) (g:ℕ→M→ℂ) (e:ℕ→ℝ)
 (he:∀ n,0≤e n) (ht:Tendsto e atTop (𝓝 0))
 (hg:∀ n,Integrable (g n) μ) (hmass:∀ n,∫ x,g n x ∂μ=1)
 (hmomI:∀ n,Integrable (fun x=>‖g n x‖*‖φ x‖) μ)
 (hmom:∀ n,∫ x,‖g n x‖*‖φ x‖ ∂μ≤e n)
 (hi:∀ n v,Integrable (fun x=>g n x • (S.shiftCore (φ x) A v:H)) μ)
 (hread:∀ n v,(B n v:H)=∫ x,g n x • (S.shiftCore (φ x) A v:H) ∂μ)
include hA he ht hg hmass hmomI hmom hi hread in
theorem actualShapeSmoothApproxMoment:SmoothApprox S.resolution.pieces B A:=by
  refine ⟨hA,fun m=>?_⟩
  obtain ⟨q,C,hC,h⟩:=hA.shift_lipschitz S m
  refine ⟨q,fun n=>C*e n,fun n=>mul_nonneg hC (he n),by simpa using ht.const_mul C,fun n v=>?_⟩
  apply S.resolution.pieces.least
  intro j
  let P:=S.read (sliceSymbol j)
  have hconst:Integrable (fun x=>g n x • (A v:H)) μ:=(hg n).smul_const _
  have hd:Integrable (fun x=>g n x • ((S.shiftCore (φ x) A v:H)-(A v:H))) μ:=by
    simpa only [smul_sub] using (hi n v).sub hconst
  have hdiff:(B n v-A v:H)=∫ x,g n x • ((S.shiftCore (φ x) A v:H)-(A v:H)) ∂μ:=by
    simp_rw [smul_sub]
    rw [integral_sub (hi n v) hconst,integral_smul_const,hmass,one_smul]
    rw [hread]
  change (1+(j:ℝ))^m*‖P ((B n v-A v:H))‖≤_
  rw [hdiff,←P.integral_comp_comm hd]
  have hp:Integrable (fun x=>P (g n x • ((S.shiftCore (φ x) A v:H)-(A v:H)))) μ:=P.integrable_comp hd
  calc
    _≤(1+(j:ℝ))^m*(∫ x,‖P (g n x • ((S.shiftCore (φ x) A v:H)-(A v:H)))‖ ∂μ):=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _=∫ x,(1+(j:ℝ))^m*‖P (g n x • ((S.shiftCore (φ x) A v:H)-(A v:H)))‖ ∂μ:=by rw [integral_const_mul]
    _≤∫ x,(‖g n x‖*‖φ x‖)*(C*S.resolution.pieces.p q v) ∂μ:=by
      apply integral_mono (hp.norm.const_mul _) ((hmomI n).mul_const _)
      intro x
      change (1+(j:ℝ))^m*‖P (g n x • ((S.shiftCore (φ x) A v:H)-(A v:H)))‖≤_
      rw [map_smul,norm_smul]
      calc
        _=‖g n x‖*((1+(j:ℝ))^m*‖P ((S.shiftCore (φ x) A v:H)-(A v:H))‖):=by ring
        _≤_:= (mul_le_mul_of_nonneg_left
          ((S.resolution.pieces.dom m j (S.shiftCore (φ x) A v-A v)).trans (h (φ x) v)) (norm_nonneg _)).trans_eq (by ring)
    _≤_:=by
      rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (hmom n) (mul_nonneg hC (apply_nonneg _ _))).trans_eq (by ring)
#print axioms XuGap.actualShapeSmoothApproxMoment
end XuGap
