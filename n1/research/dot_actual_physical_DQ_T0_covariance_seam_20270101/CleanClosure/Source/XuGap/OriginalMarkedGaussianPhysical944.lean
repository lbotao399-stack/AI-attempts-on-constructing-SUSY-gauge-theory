import XuGap.OriginalMarkedGaussianSpectrum944

/-! The complete finite physical-coordinate real comparison
Gaussian determinant reduction. C,Q are actual covariance and
precision, and T is the actual PSD tilt with half-precision bound.
No fitted eigenvalues or independence of physical coordinates.
The original selected covariance/tilt bound must still be supplied. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
set_option maxHeartbeats 2200000
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def originalRealQuadratic944 (Q:Matrix ι ι ℝ) (z:ι→ℝ) : ℝ :=
  star z ⬝ᵥ Q *ᵥ z

omit [DecidableEq ι] in
theorem originalRealQuadraticMeas944 (Q:Matrix ι ι ℝ) :
    Measurable (originalRealQuadratic944 Q) := by
  unfold originalRealQuadratic944
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial]
  fun_prop

theorem originalRealQuadraticCongr944 (Q M:Matrix ι ι ℝ) (z:ι→ℝ) :
    originalRealQuadratic944 Q (M.toLin' z)=originalRealQuadratic944 (star M*Q*M) z := by
  simp only [originalRealQuadratic944,Matrix.toLin'_apply,star_mulVec,dotProduct_mulVec,vecMul_vecMul]
  rfl

theorem originalRealQuadraticDiagonal944 (u:ι→ℝ) (z:ι→ℝ) :
    originalRealQuadratic944 (diagonal u) z=∑ i,u i*(z i)^2 := by
  unfold originalRealQuadratic944
  simp only [Matrix.mulVec_diagonal,dotProduct,Pi.star_apply,star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem originalPhysicalMarkedGaussianBound944 (C Q T:Matrix ι ι ℝ)
    (hQ:Q.PosDef) (hC:Q*C=1)
    (hT:T.PosSemidef) (hHalf:((1/2:ℝ) • Q-T).PosSemidef) :
    (∫ z:ι→ℝ,Real.exp (-originalRealQuadratic944 (Q-T) z/2)) /
    (∫ z:ι→ℝ,Real.exp (-originalRealQuadratic944 Q z/2))
      ≤Real.exp (trace (C*T)) := by
  obtain ⟨M,u,hM,hq,ht,hu,hu1,htrace⟩:=originalWhitenSpectrum944 C Q T hQ hC hT hHalf
  have qform:∀ z, originalRealQuadratic944 Q (M.toLin' z)=∑ i,(z i)^2:=by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  have rform:∀ z, originalRealQuadratic944 (Q-T) (M.toLin' z)=∑ i,(1-u i)*(z i)^2:=by
    intro z
    have d:star M*(Q-T)*M=diagonal (fun i=>1-u i):=by
      rw [Matrix.mul_sub,Matrix.sub_mul,hq,ht,←diagonal_one,←diagonal_sub]
    rw [originalRealQuadraticCongr944,d,originalRealQuadraticDiagonal944]
  exact originalPhysicalGaussianTilt944 M hM _ _
    (originalRealQuadraticMeas944 Q) (originalRealQuadraticMeas944 (Q-T))
    u qform rform hu hu1 htrace.le

#print axioms originalRealQuadraticMeas944
#print axioms originalRealQuadraticCongr944
#print axioms originalRealQuadraticDiagonal944
#print axioms originalPhysicalMarkedGaussianBound944
end
end XuGap
