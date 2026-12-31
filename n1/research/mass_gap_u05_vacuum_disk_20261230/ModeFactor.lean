import SeaDisk.Quadratics

/-! Every interior spectral pair divides the original polynomial already in the first power. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder
variable {x m : ℝ}

theorem paired_factor (w : 0 < x) (e : x < 1) (d : massQuad x ∣ P^4) (h : Mirrored P) :
    ∃ z : ℂ, massQuad x = C ((1-x:ℝ):ℂ) * (X^2+C (-(z^2))) ∧
      (X^2+C (-(z^2))) ∣ P := by
  have a : ((1-x:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr e).ne'
  obtain ⟨z,v⟩ := IsAlgClosed.exists_pow_nat_eq (-(x:ℂ) / ((1-x:ℝ):ℂ))
    (show 0 < 2 by decide)
  rw [eq_div_iff a] at v
  have t : (massQuad x).eval z = 0 := by
    rw [massQuad,eval_add,eval_C,eval_mul,eval_C,eval_pow,eval_X,v,add_neg_cancel]
  have g : P.eval z = 0 := by
    have u := eval_dvd (x:=z) d
    rw [t,eval_pow,zero_dvd_iff] at u
    by_contra b
    exact pow_ne_zero _ b u
  have f : z ≠ 0 := by
    intro r
    rw [r,zero_pow (by decide),zero_mul,eq_comm,neg_eq_zero] at v
    exact Complex.ofReal_ne_zero.mpr w.ne' v
  refine ⟨z,?_,split_opposite h g f⟩
  rw [massQuad,mul_add,← map_mul,mul_comm _ (-(z^2)),neg_mul,v,neg_neg]
  ring

theorem bright_remainder (h : Mirrored ((X^2+C (-(z^2)))*P))
    (a : Axial ((X^2+C (-(z^2)))*P)) (w : 0 ≤ ((X^2+C (-(z^2)))*P).eval 1) :
    Bright P := by
  have g : 0 ≤ -(z^2) := a z (by simp)
  apply bright_axis ((mirror_quad _).cancel (by
    intro e
    have v : (X^2+C (-(z^2))).natDegree = 2 := natDegree_X_pow_add_C
    rw [e] at v
    simp at v) h) a.tail
  apply eval_tail (b:=1+‖-(z^2)‖) _ (by positivity) w
  rw [eval_add,eval_pow,eval_X,eval_C,one_pow,Complex.ofReal_add,Complex.ofReal_one,← axis_norm g]

#print axioms SeaDisk.paired_factor
#print axioms SeaDisk.bright_remainder

end SeaDisk
end
