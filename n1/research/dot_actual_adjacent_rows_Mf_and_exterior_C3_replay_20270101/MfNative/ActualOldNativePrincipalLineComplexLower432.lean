import ActualHistoryPrincipalCommonLower432
import ActualHistoryAliasLineDecay432

/-! Actual normalized principal line lower on a common thin
complex strip, derived from the genuine real principal line
and finite exponential drift per exact ordered line term. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section

theorem actualOldNativePrincipalLineDrift432 (L:ℕ)(hL:0<L)
    (p:HistMomentum)(i:Fin 4)(w:ℝ)(hw:0≤w)(hw1:w≤1)
    (hy:|(p i).im|≤w):
    ‖histLine L (histScale L p) i-
      histLine L (histScale L (fun i=>((p i).re:ℂ))) i‖≤2*w*(L:ℝ):=by
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  unfold histLine
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑j:Fin L,‖Complex.exp (Complex.I*(j.val:ℂ)*histScale L p i)-
      Complex.exp (Complex.I*(j.val:ℂ)*histScale L (fun i=>((p i).re:ℂ)) i)‖:=norm_sum_le _ _
    _≤∑j:Fin L,2*w:=by
      apply Finset.sum_le_sum
      intro j _
      let a:=Complex.I*(j.val:ℂ)*histScale L (fun i=>((p i).re:ℂ)) i
      let b:ℂ:=-(j.val:ℂ)*((p i).im:ℂ)/(L:ℂ)
      have hab:Complex.I*(j.val:ℂ)*histScale L p i=a+b:=by
        unfold a b histScale
        rw [show p i=((p i).re:ℂ)+Complex.I*((p i).im:ℂ) by
          apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]]
        field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
        ring_nf
        simp [Complex.I_sq] <;> ring
      have ha:‖Complex.exp a‖=1:=by
        rw [Complex.norm_exp]
        simp [a,histScale,Complex.mul_re,Complex.mul_im,Complex.div_natCast_re,Complex.div_natCast_im]
      have hj:(j.val:ℝ)≤L:=by exact_mod_cast j.isLt.le
      have hb:‖b‖≤w:=by
        unfold b
        rw [norm_div,norm_mul,norm_neg,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
        apply (div_le_iff₀ hLp).mpr
        exact (mul_le_mul hj hy (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [hab,Complex.exp_add,←mul_sub_one,norm_mul,ha,one_mul]
      exact (Complex.norm_exp_sub_one_le (hb.trans hw1)).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
    _=_:=by simp [nsmul_eq_mul];ring

theorem actualOldNativePrincipalLineComplexLower432(L:ℕ)(hL:0<L)
    (p:HistMomentum)(i:Fin 4)(w:ℝ)(hw:0≤w)
    (hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hx:|(p i).re|≤3*Real.pi/2)(hy:|(p i).im|≤w):
    (actualHistPrincipalLineLowerConst432/2)*(L:ℝ)≤‖histLine L (histScale L p) i‖:=by
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  have hR:=actualHistPrincipalLineRealLower432 L hL (fun j=>((p j).re:ℂ)) i (by simp) (by simpa using hx)
  have hreal:actualHistPrincipalLineLowerConst432*(L:ℝ)≤
      ‖histLine L (histScale L (fun j=>((p j).re:ℂ))) i‖:=(le_div_iff₀ hLp).mp hR
  have hd:=actualOldNativePrincipalLineDrift432 L hL p i w hw hw1 hy
  have ht:=norm_sub_norm_le (histLine L (histScale L (fun j=>((p j).re:ℂ))) i)
    (histLine L (histScale L p) i)
  rw [norm_sub_rev] at ht
  nlinarith [mul_le_mul_of_nonneg_right hw0 hLp.le]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePrincipalLineDrift432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePrincipalLineComplexLower432
