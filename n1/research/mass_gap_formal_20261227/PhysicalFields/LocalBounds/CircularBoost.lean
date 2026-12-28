import LocalBounds.CircularTensor
/-! Extend compact covariance of actual angular coefficients to
real boosts. Existence of an intertwiner is continued in a linear
space. No analytic dependence of the intertwiners is needed. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {d : B →ₗ[ℂ] E} {w : E} {F : B →ₗ[ℂ] V}

variable {n : ℕ} {X : B →ₗ[ℂ] (Fin n → V)}
    {poly : tensorOrbits A} {hz : direction z 0 = 1}

theorem Compose.circular_intertwiner (a : circularTensor poly hz d w X)
    (u : ℂ) :
    ∃ (L : Module.End ℂ B) (R S : Module.End ℂ E),
      (∀ b, d (L b) = R (d b)) ∧
      (∀ b, d (LinearMap.adjoint L b) = S (d b)) ∧ R w = w ∧
      ∀ b, twistedForms poly hz X u b = X (L b) := by
  obtain ⟨L,R,chain,fixed,e⟩ := a
  refine angular_continue (twisted_entire poly hz X) ?_ u
  intro t
  let r := Circle.exp t
  refine ⟨(L r).toLinearEquiv.toLinearMap,(R r).toLinearEquiv.toLinearMap,
    (R r).symm.toLinearEquiv.toLinearMap,chain r,?_,fixed r,?_⟩
  · intro b
    rw [unitary_adjoint]
    apply (R r).injective
    change R r (d ((L r).symm b)) = R r ((R r).symm (d b))
    rw [← chain,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  · intro b
    funext k
    change twistedForms poly hz X (imagAngle t) b k = X (L r b) k
    rw [twisted_value,e,smul_smul,← Complex.exp_add,mul_neg,neg_add_cancel,
      Complex.exp_zero,one_smul]

theorem Compose.circular_boost (a : circularTensor poly hz d w X) (t : ℝ) :
    ∃ (L : Module.End ℂ B) (R S : Module.End ℂ E),
      (∀ b, d (L b) = R (d b)) ∧
      (∀ b, d (LinearMap.adjoint L b) = S (d b)) ∧ R w = w ∧
      ∀ b k, A (labBoost z t) (X b k) = (Real.exp (t*2) : ℂ) • X (L b) k := by
  obtain ⟨L,R,S,f,g,h,e⟩ := circular_intertwiner a t
  refine ⟨L,R,S,f,g,h,?_⟩
  intro b k
  rw [← e,twisted_value,complex_lab_real,smul_smul,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_ofNat,← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero,one_smul]

#print axioms XuGap.Compose.circular_intertwiner
#print axioms XuGap.Compose.circular_boost
end XuGap
