import XuGap.RealCutoff
import XuGap.ScaledField
noncomputable section
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
theorem actualFieldGrowth_fromSmall (a:ℝ) (ha:0≤a) {C:ℝ} (hC:0≤C)
    (h:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint F E 0‖≤C*E^a) :
    ∃ D:ℝ, FieldGrowth (fun E=>physicalPoint F E 0) a D (fieldDegree F) := by
  let B:=fieldConstant F*2^(fieldDegree F)
  let D:=C+B*8^a+fieldConstant F
  have hn:=fieldConstant_nonneg F
  have hB:0≤B:=by positivity
  have hD:0≤D:=by positivity
  have hpos:0≤B*8^a:=by positivity
  have hcD:C≤D:=by unfold D;linarith
  have hfD:fieldConstant F≤D:=by unfold D;linarith
  refine ⟨D,⟨ha,hD,?_,?_⟩⟩
  · intro E he he'
    by_cases hsmall:E≤1/8
    · exact (h E he hsmall).trans (mul_le_mul_of_nonneg_right hcD (Real.rpow_nonneg he.le _))
    · have hBound:=physicalPoint_bound F he.le 0
      have hBE : ‖physicalPoint F E 0‖≤B := hBound.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hn)
      have hpow : (1/8:ℝ)^a≤E^a :=
        Real.rpow_le_rpow (by norm_num) (not_le.mp hsmall).le ha
      have hm : 1≤8^a*E^a := by
        calc
          _ = 8^a*(1/8:ℝ)^a := by
            rw [← Real.mul_rpow (by norm_num : 0≤(8:ℝ)) (by norm_num : 0≤(1/8:ℝ))]
            norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num) _)
      exact hBE.trans (calc
        B≤B*(8^a*E^a):=le_mul_of_one_le_right hB hm
        _=(B*8^a)*E^a:=by ring
        _≤D*E^a:=mul_le_mul_of_nonneg_right (by unfold D; linarith) (Real.rpow_nonneg he.le _))
  · intro E he
    exact (physicalPoint_bound F (by linarith :0≤E) 0).trans
      (mul_le_mul_of_nonneg_right hfD (by positivity))
#print axioms XuGap.actualFieldGrowth_fromSmall
end XuGap
