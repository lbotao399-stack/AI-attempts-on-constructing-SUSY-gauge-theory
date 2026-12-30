import Paper.Target

namespace Paper
open Matrix Complex
open scoped InnerProductSpace
noncomputable section
set_option simprocs false

/-- The infinitesimal generator along an actual real translation direction. -/
def QuantumTheory.directionalMomentum (T : QuantumTheory) (b : Space) (ψ : T.H) : T.H :=
  -I • deriv (fun t : ℝ => T.poincare (t • b) 1 ψ) 0

/-- Actual target group law and coordinate differentiability imply the
Lorentz-transformed one-parameter translation generator identity. This
is an operator-domain bridge, not a construction of the representation. -/
theorem lorentz_directionalMomentum_covariant {T : QuantumTheory}
    (h : IsWightman T) (A : SpecialLinearGroup (Fin 2) ℂ)
    (μ : Fin 4) (ψ : T.domain) :
    T.directionalMomentum
        (WithLp.toLp 2 (lorentz A *ᵥ (EuclideanSpace.single μ (1:ℝ)).ofLp))
        (T.poincare 0 A ψ) =
      T.poincare 0 A (T.momentum μ ψ) := by
  let e : Space := EuclideanSpace.single μ 1
  let w : Space := WithLp.toLp 2 (lorentz A *ᵥ e.ofLp)
  let L : T.H →L[ℝ] T.H :=
    (T.poincare 0 A).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let f : ℝ → T.H := fun t => T.poincare (t • e) 1 (ψ:T.H)
  have hcurve (t : ℝ) :
      T.poincare (t • w) 1 (T.poincare 0 A ψ) = L (f t) := by
    have hm : WithLp.toLp 2 (lorentz A *ᵥ (t • e).ofLp) = t • w := by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
    have g1 := congrArg (fun E : T.H ≃ₗᵢ[ℂ] T.H => E (ψ:T.H))
      (h.poincare_mul 0 (t • e) A 1)
    simp only [zero_add, mul_one, LinearIsometryEquiv.trans_apply] at g1
    rw [hm] at g1
    have g2 := congrArg (fun E : T.H ≃ₗᵢ[ℂ] T.H => E (ψ:T.H))
      (h.poincare_mul (t • w) 0 1 A)
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, add_zero,
      one_mul, LinearIsometryEquiv.trans_apply] at g2
    exact g2.symm.trans g1
  have hd : HasDerivAt f (deriv f 0) 0 := (h.momentum_domain μ (ψ:T.H) ψ.property).hasDerivAt
  have hc : HasDerivAt (fun t : ℝ => L (f t)) (L (deriv f 0)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hd
  have heq : (fun t : ℝ => T.poincare (t • w) 1 (T.poincare 0 A ψ)) =
      (fun t : ℝ => L (f t)) := funext hcurve
  change -I • deriv (fun t : ℝ => T.poincare (t • w) 1 (T.poincare 0 A ψ)) 0 =
    T.poincare 0 A (-I • deriv f 0)
  rw [heq,hc.deriv]
  exact (map_smul (T.poincare 0 A) (-I) (deriv f 0)).symm

end
end Paper

#print axioms Paper.lorentz_directionalMomentum_covariant
