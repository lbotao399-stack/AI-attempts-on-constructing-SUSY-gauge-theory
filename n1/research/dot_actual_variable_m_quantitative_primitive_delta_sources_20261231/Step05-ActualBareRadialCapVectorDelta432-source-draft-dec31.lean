import ActualBareWilsonGroupedSign432
import Mathlib.Tactic

/-! Uniform Lipschitz constant of the literal radial cap, independent
of the exponentially small threshold. Abstract normed vector lemma is
applied to the actual finite Hilbert-Schmidt block vector. Source draft. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualBareRadialCapVector432 (λ:ℝ)(v:E):E:=
  actualBareBlockProfile (‖v‖^2/λ^2) • v

theorem actualBareRadialCapVectorNorm432 (λ:ℝ)(hλ:0<λ)(v:E):
    ‖actualBareRadialCapVector432 λ v‖≤2*λ:=by
  by_cases hv:2*λ≤‖v‖
  · have hcap:4≤‖v‖^2/λ^2:=(le_div_iff₀ (sq_pos_of_pos hλ)).mpr (by nlinarith)
    simp [actualBareRadialCapVector432,actualBareBlockProfile_zero _ hcap,hλ.le]
  · unfold actualBareRadialCapVector432
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (actualBareBlockProfile_nonneg _)]
    calc
      _≤1*‖v‖:=mul_le_mul_of_nonneg_right (actualBareBlockProfile_le_one _) (norm_nonneg _)
      _≤_:=by linarith

theorem actualBareRadialCapVectorDelta432 (λ:ℝ)(hλ:0<λ)(M:ℝ)(hM:0≤M)
    (hLip:∀ x y:ℝ,|actualBareBlockProfile x-actualBareBlockProfile y|≤M*|x-y|)
    (v w:E):
    ‖actualBareRadialCapVector432 λ v-actualBareRadialCapVector432 λ w‖≤
      max 2 (1+18*M)*‖v-w‖:=by
  by_cases hv:‖v‖≤3*λ
  · by_cases hw:‖w‖≤3*λ
    · let x:=‖v‖^2/λ^2
      let y:=‖w‖^2/λ^2
      have hdist:|‖v‖-‖w‖|≤‖v-w‖:=abs_norm_sub_norm_le _ _
      have hxy:|x-y|≤6/λ*‖v-w‖:=by
        dsimp [x,y]
        rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg λ),show ‖v‖^2-‖w‖^2=(‖v‖-‖w‖)*(‖v‖+‖w‖) by ring,
          abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg w))]
        apply (div_le_iff₀ (sq_pos_of_pos hλ)).mpr
        have hp:=mul_le_mul hdist (show ‖v‖+‖w‖≤6*λ by linarith) (add_nonneg (norm_nonneg v) (norm_nonneg w)) (norm_nonneg (v-w))
        calc
          _≤‖v-w‖*(6*λ):=hp
          _=(6/λ*‖v-w‖)*λ^2:=by field_simp
      have hχ:= (hLip x y).trans (mul_le_mul_of_nonneg_left hxy hM)
      have hdecomp:actualBareRadialCapVector432 λ v-actualBareRadialCapVector432 λ w=
          actualBareBlockProfile x • (v-w)+
          (actualBareBlockProfile x-actualBareBlockProfile y) • w:=by
        simp only [actualBareRadialCapVector432,x,y,smul_sub,sub_smul]; abel
      rw [hdecomp]
      calc
        _≤‖actualBareBlockProfile x • (v-w)‖+
            ‖(actualBareBlockProfile x-actualBareBlockProfile y) • w‖:=norm_add_le ..
        _=actualBareBlockProfile x*‖v-w‖+
            |actualBareBlockProfile x-actualBareBlockProfile y|*‖w‖:=by
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (actualBareBlockProfile_nonneg _)]
        _≤1*‖v-w‖+(M*(6/λ*‖v-w‖))*(3*λ):=add_le_add
          (mul_le_mul_of_nonneg_right (actualBareBlockProfile_le_one _) (norm_nonneg _))
          (mul_le_mul hχ hw (norm_nonneg _) (mul_nonneg hM (mul_nonneg (div_nonneg (by norm_num) hλ.le) (norm_nonneg _))))
        _=(1+18*M)*‖v-w‖:=by field_simp <;> ring
        _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    · have hwzero:actualBareRadialCapVector432 λ w=0:=by
        unfold actualBareRadialCapVector432
        have hcap:4≤‖w‖^2/λ^2:=(le_div_iff₀ (sq_pos_of_pos hλ)).mpr (by nlinarith)
        rw [actualBareBlockProfile_zero _ hcap,zero_smul]
      by_cases hv2:2*λ≤‖v‖
      · have hvzero:actualBareRadialCapVector432 λ v=0:=by
          unfold actualBareRadialCapVector432
          rw [actualBareBlockProfile_zero _ ((le_div_iff₀ (sq_pos_of_pos hλ)).mpr (by nlinarith)),zero_smul]
        rw [hwzero,hvzero,sub_self,norm_zero]; positivity
      · have hd:λ≤‖v-w‖:=by
          nlinarith [norm_sub_norm_le w v,norm_sub_rev w v]
        rw [hwzero,sub_zero]
        exact (actualBareRadialCapVectorNorm432 λ hλ v).trans
          ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  · have hvzero:actualBareRadialCapVector432 λ v=0:=by
      unfold actualBareRadialCapVector432
      rw [actualBareBlockProfile_zero _ ((le_div_iff₀ (sq_pos_of_pos hλ)).mpr (by nlinarith)),zero_smul]
    by_cases hw2:2*λ≤‖w‖
    · have hwzero:actualBareRadialCapVector432 λ w=0:=by
        unfold actualBareRadialCapVector432
        rw [actualBareBlockProfile_zero _ ((le_div_iff₀ (sq_pos_of_pos hλ)).mpr (by nlinarith)),zero_smul]
      rw [hvzero,hwzero,sub_self,norm_zero]; positivity
    · have hd:λ≤‖v-w‖:=by nlinarith [norm_sub_norm_le v w]
      rw [hvzero,zero_sub,norm_neg]
      exact (actualBareRadialCapVectorNorm432 λ hλ w).trans
        ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareRadialCapVectorDelta432
