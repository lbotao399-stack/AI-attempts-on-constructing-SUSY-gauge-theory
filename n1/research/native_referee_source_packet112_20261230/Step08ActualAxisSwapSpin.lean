import Paper.Symmetry
import Step08AxisSwapSpinKernel
namespace Paper
open Matrix Complex
noncomputable section

def axisSwapScale : ℂ := (Real.sqrt (1/2:ℝ):ℝ)

theorem axisSwapScale_sq : axisSwapScale*axisSwapScale=1/2 := by
  unfold axisSwapScale
  have h : Real.sqrt (1/2:ℝ)*Real.sqrt (1/2:ℝ)=1/2 := Real.mul_self_sqrt (by norm_num)
  rw [← Complex.ofReal_mul,h]
  norm_num

def axisSwapNormal (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  axisSwapScale • (gamma i-gamma j)

def axisSwapSpin (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  I • (gammaFive*axisSwapNormal i j)

theorem gammaFive_right_anticomm (i : Fin 4) : gamma i*gammaFive= -(gammaFive*gamma i) := by
  rw [show gammaFive*gamma i= -(gamma i*gammaFive) from YM.CF.gradingSwap i,neg_neg]

theorem actual_axisSwapSpin_binding (i j : Fin 4) (h : i≠j) :
    axisSwapSpin i j*axisSwapSpin i j=1 ∧
    (axisSwapSpin i j)ᵀ*chargeConj*axisSwapSpin i j=chargeConj ∧
    axisSwapSpin i j*gammaFive*axisSwapSpin i j= -gammaFive := by
  have hg := clifford_axis_difference_square (gamma i) (gamma j) axisSwapScale
    (YM.CF.gammaOne i) (YM.CF.gammaOne j) (YM.CF.gammaSwap i j h) axisSwapScale_sq
  have hp := clifford_axis_difference_anticomm (gamma i) (gamma j) gammaFive axisSwapScale
    (gammaFive_right_anticomm i) (gammaFive_right_anticomm j)
  have hc := clifford_axis_difference_charge (gamma i) (gamma j) chargeConj axisSwapScale
    (gamma_charge i) (gamma_charge j)
  have hs := clifford_reflection_quarter_algebra chargeConj gammaFive (axisSwapNormal i j)
    five_sq hg hp five_transpose five_charge hc
  exact ⟨hs.1,hs.2.1,hs.2.2.1⟩

/-- Literal author gamma spin matrix exactly exchanges the two axes and
leaves the other two. This is the linear Pin action, not OS conjugation. -/
theorem actual_axisSwapSpin_gamma (i j k : Fin 4) (h : i≠j) :
    axisSwapSpin i j*gamma k*axisSwapSpin i j=gamma (Equiv.swap i j k) := by
  by_cases hi : k=i
  · subst k
    rw [Equiv.swap_apply_left]
    exact clifford_exchange_first gammaFive (gamma i) (gamma j) axisSwapScale five_sq
      (YM.CF.gammaOne i) (YM.CF.gammaOne j) (YM.CF.gammaSwap i j h)
      (gammaFive_right_anticomm i) (gammaFive_right_anticomm j) axisSwapScale_sq
  · by_cases hj : k=j
    · subst k
      rw [Equiv.swap_apply_right]
      exact clifford_exchange_second gammaFive (gamma i) (gamma j) axisSwapScale five_sq
        (YM.CF.gammaOne i) (YM.CF.gammaOne j) (YM.CF.gammaSwap i j h)
        (gammaFive_right_anticomm i) (gammaFive_right_anticomm j) axisSwapScale_sq
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      have hg := clifford_axis_difference_anticomm (gamma i) (gamma j) (gamma k) axisSwapScale
        (YM.CF.gammaSwap i k (Ne.symm hi)) (YM.CF.gammaSwap j k (Ne.symm hj))
      exact clifford_reflection_other_gamma gammaFive (axisSwapNormal i j) (gamma k)
        (actual_axisSwapSpin_binding i j h).1 hg (YM.CF.gradingSwap k)

theorem axisSwapNormal_star (i j : Fin 4) : star (axisSwapNormal i j)=axisSwapNormal i j := by
  unfold axisSwapNormal axisSwapScale
  rw [star_smul,star_sub,show star (gamma i)=gamma i from (YM.CF.gammaAdj i).star_eq,
    show star (gamma j)=gamma j from (YM.CF.gammaAdj j).star_eq]
  simp

theorem actual_axisSwapSpin_star (i j : Fin 4) : star (axisSwapSpin i j)=axisSwapSpin i j := by
  unfold axisSwapSpin
  rw [star_smul,star_mul,axisSwapNormal_star,show star gammaFive=gammaFive from YM.CF.gradingAdj.star_eq,
    show star I= -I from Complex.conj_I]
  have hp := clifford_axis_difference_anticomm (gamma i) (gamma j) gammaFive axisSwapScale
    (gammaFive_right_anticomm i) (gammaFive_right_anticomm j)
  rw [show axisSwapNormal i j*gammaFive= -(gammaFive*axisSwapNormal i j) from hp,
    smul_neg,neg_smul,neg_neg]

#print axioms axisSwapScale_sq
#print axioms actual_axisSwapSpin_binding
#print axioms actual_axisSwapSpin_gamma
#print axioms axisSwapNormal_star
#print axioms actual_axisSwapSpin_star
end
end Paper
