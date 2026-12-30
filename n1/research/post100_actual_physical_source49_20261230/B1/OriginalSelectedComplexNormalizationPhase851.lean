import XuGap.OriginalMarkedComplexGaussian944

/-! Same actual normalized selected complex Gaussian partition: all
precision dependence is a positive real Jacobian, and the complex
β phase is exactly shared. This is stronger than modulus-only and
feeds the actual protected score. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalSelectedComplexPrecisionPhase851 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef)
    (β:ℂ) (_hβ:0<β.re) :
    originalComplexPartition944 Q β * originalComplexPartition944 (1:Matrix ι ι ℝ) 1 =
    originalComplexPartition944 Q 1 * originalComplexPartition944 (1:Matrix ι ι ℝ) β := by
  obtain ⟨M,u,hM,hq,_⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  have hform : ∀ z, originalRealQuadratic944 Q (M.toLin' z)=∑ i,(z i)^2 := by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  have hdiag : ∀ z, originalRealQuadratic944 (1:Matrix ι ι ℝ) z=∑ i,(z i)^2 := by
    intro z
    rw [←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  have hchange (b:ℂ) : originalComplexPartition944 (1:Matrix ι ι ℝ) b =
      |M.det⁻¹| • originalComplexPartition944 Q b := by
    let f:=fun z:ι→ℝ=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)
    have hQmeas:=originalRealQuadraticMeas944 Q
    have hf:StronglyMeasurable f:=by dsimp [f]; exact (by fun_prop : Measurable (fun z=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2))).stronglyMeasurable
    have h := originalCommonComplexChange944 M hM f hf
    have he : ∀ z,f (M.toLin' z)=Complex.exp (-b*(originalRealQuadratic944 (1:Matrix ι ι ℝ) z:ℂ)/2) :=by
      intro z
      change Complex.exp (-b*(originalRealQuadratic944 Q (M.toLin' z):ℂ)/2)=
        Complex.exp (-b*(originalRealQuadratic944 (1:Matrix ι ι ℝ) z:ℂ)/2)
      rw [hform,hdiag]
    simp_rw [he] at h
    exact h
  rw [hchange β,hchange 1]
  simp only [Complex.real_smul]
  ring

#print axioms originalSelectedComplexPrecisionPhase851
end
end XuGap
