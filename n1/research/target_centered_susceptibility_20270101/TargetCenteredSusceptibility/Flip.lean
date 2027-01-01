import TargetCenteredSusceptibility.Index

/-! Congruence under sign reversal of the centered mass. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativePhase
open Paper Matrix Complex Polynomial MeasureTheory
open DoubledMassTarget DoubledMassNativeJets
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators
noncomputable section
variable {N : ℕ+}

/-- An operator identity for reversing the centered mass. -/
theorem massive_flip (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (m : ℝ) :
    massive cut U (-m)=signedV cut U*star (massive cut U m) := by
  have hV := (signedV_unit cut U h).2
  have e : ∀ t : ℝ, massive cut U t = ((1+t)/2) • (1 : FieldOp N)+
      ((1-t)/2) • signedV cut U := by
    intro t
    unfold massive overlap signedV
    module
  rw [e,e]
  simp only [star_add,star_smul,star_trivial,star_one,mul_add,mul_smul_comm,mul_one,hV]
  module

theorem gluino_flip_sq (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (k : ℤ) (hidx : latticeIndex cut U=4*k) (m : ℝ) :
    gluinoIntegral cut U (-m) 0 ^ 2=gluinoIntegral cut U m 0 ^ 2 := by
  have e := signedV_phase cut U h k hidx
  have d := gluino_sq cut U h (-1)
  have hm : massive cut U (-1)=signedV cut U := by
    unfold massive overlap signedV
    norm_num
    module
  rw [e,one_pow,hm] at d
  rw [gluino_sq cut U h,gluino_sq cut U h,massive_flip cut U h,
    Matrix.det_mul,← d,one_mul]
  change det ((massive cut U m)ᴴ)=det (massive cut U m)
  rw [Matrix.det_conjTranspose,← gluino_sq cut U h,star_pow,gluino_real cut U h]

def centeredPoint (cut : Lattice N) (U : GaugeField N) : ℂ[X] :=
  pointPoly (onSpin chargeConj*overlap cut U) (onSpin chargeConj*(1-overlap cut U))

theorem centeredPoint_eval (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (m : ℝ) : (centeredPoint cut U).eval (m:ℂ)=
      gluinoIntegral cut U m 0*massIntegral N := by
  rw [centeredPoint,point_eval]
  have e : onSpin chargeConj*overlap cut U +
      (m:ℂ) • (onSpin chargeConj*(1-overlap cut U)) =
      onSpin chargeConj*massive cut U m := by
    unfold massive
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      smul_sub,sub_smul,one_smul]
    module
  rw [e]
  exact gluino_berezin cut U h m

theorem centeredPoint_even (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (k : ℤ) (hidx : latticeIndex cut U=4*k) :
    (centeredPoint cut U).comp (-X)=centeredPoint cut U := by
  let f := centeredPoint cut U
  have hs : (f.comp (-X))^2=f^2 := by
    refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
      ((Set.Ioc_infinite (zero_lt_one : (0:ℝ)<1)).image Complex.ofReal_injective.injOn))
    rintro z ⟨m,hm,rfl⟩
    change ((f.comp (-X))^2).eval (m:ℂ)=(f^2).eval (m:ℂ)
    simp only [eval_pow,eval_comp,eval_neg,eval_X,← Complex.ofReal_neg,f,centeredPoint_eval cut U h,mul_pow]
    rw [gluino_flip_sq cut U h k hidx]
  have d : f.comp (-X)=f ∨ f.comp (-X)=-f := by
    have e : (f.comp (-X)-f)*(f.comp (-X)+f)=0 := by
      linear_combination hs
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases d with he|he
  · exact he
  · exfalso
    have e := congrArg (eval (1:ℂ)) he
    simp only [eval_comp,eval_neg,eval_X] at e
    have h1 : gluinoIntegral cut U 1 0=1 := by
      simp [gluinoIntegral,massive_one,charge_ne]
    have em : f.eval (-1)=massIntegral N := by
      simpa [f,signedV_phase cut U h k hidx] using centeredPoint_eval cut U h (-1)
    have ep : f.eval 1=massIntegral N := by
      simpa [f,h1] using centeredPoint_eval cut U h 1
    rw [em,ep] at e
    exact mass_ne (by linear_combination e/2)

end
end DoubledMassNativePhase
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.massive_flip
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.gluino_flip_sq
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.centeredPoint
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.centeredPoint_eval
#print axioms TargetCenteredSusceptibility.DoubledMassNativePhase.centeredPoint_even
