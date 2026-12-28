import XuGap.ActualShiftSeminormLipschitz
import XuGap.SmoothApproximation
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
 {A:Module.End ℂ S.resolution.smooth}
 (hA:ActualSeminormRegular S A)
 (B:ℕ→Module.End ℂ S.resolution.smooth)
 (g:ℕ→Momentum→ℂ) (e:ℕ→ℝ)
 (he:∀ n,0≤e n) (ht:Tendsto e atTop (𝓝 0))
 (hg:∀ n,Integrable (g n)) (hmass:∀ n,∫ x,g n x=1)
 (hnorm:∀ n,∫ x,‖g n x‖≤1)
 (hsupp:∀ n x,g n x≠0→‖x‖≤e n)
 (hi:∀ n v,Integrable (fun x=>g n x • (S.shiftCore x A v:H)))
 (hread:∀ n v,(B n v:H)=∫ x,g n x • (S.shiftCore x A v:H))
include hA he ht hg hmass hnorm hsupp hi hread in
theorem actualShapeSmoothApprox:SmoothApprox S.resolution.pieces B A:=by
  refine ⟨hA,fun m=>?_⟩
  obtain ⟨q,C,hC,h⟩:=hA.shift_lipschitz S m
  refine ⟨q,fun n=>C*e n,fun n=>mul_nonneg hC (he n),by simpa using ht.const_mul C,fun n v=>?_⟩
  apply S.resolution.pieces.least
  intro j
  let P:=S.read (sliceSymbol j)
  have hconst:Integrable (fun x=>g n x • (A v:H)):=(hg n).smul_const _
  have hd:Integrable (fun x=>g n x • ((S.shiftCore x A v:H)-(A v:H))):=by
    simpa only [smul_sub] using (hi n v).sub hconst
  have hdiff:(B n v-A v:H)=∫ x,g n x • ((S.shiftCore x A v:H)-(A v:H)):=by
    simp_rw [smul_sub]
    rw [integral_sub (hi n v) hconst,integral_smul_const,hmass,one_smul]
    rw [hread]
  change (1+(j:ℝ))^m*‖P ((B n v-A v:H))‖≤_
  rw [hdiff,←P.integral_comp_comm hd]
  have hp:Integrable (fun x=>P (g n x • ((S.shiftCore x A v:H)-(A v:H)))):=P.integrable_comp hd
  calc
    _≤(1+(j:ℝ))^m*(∫ x,‖P (g n x • ((S.shiftCore x A v:H)-(A v:H)))‖):=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _=∫ x,(1+(j:ℝ))^m*‖P (g n x • ((S.shiftCore x A v:H)-(A v:H)))‖:=by rw [integral_const_mul]
    _≤∫ x,‖g n x‖*(C*e n*S.resolution.pieces.p q v):=by
      apply integral_mono (hp.norm.const_mul _) ((hg n).norm.mul_const _)
      intro x
      change (1+(j:ℝ))^m*‖P (g n x • ((S.shiftCore x A v:H)-(A v:H)))‖≤_
      rw [map_smul,norm_smul]
      by_cases hx:g n x=0
      · simp [hx]
      calc
        _=‖g n x‖*((1+(j:ℝ))^m*‖P ((S.shiftCore x A v:H)-(A v:H))‖):=by ring
        _≤_:=by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact ((S.resolution.pieces.dom m j (S.shiftCore x A v-A v)).trans (h x v)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsupp n x hx) hC) (apply_nonneg _ _))
    _≤_:=by
      rw [integral_mul_const]
      exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg hC (he n)) (apply_nonneg _ _)) (hnorm n)
#print axioms XuGap.actualShapeSmoothApprox
end XuGap
