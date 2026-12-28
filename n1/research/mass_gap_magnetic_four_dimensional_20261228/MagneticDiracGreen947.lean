import XuGap.MagneticCoverGreen947
import XuGap.MagneticDiracAnticommutator947
namespace XuGap.MagneticDiracGreen947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCoverDescent947 XuGap.MagneticCoverCov947 XuGap.MagneticPhysicalSeam947
open XuGap.MagneticCoverGreen947 XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

theorem cov_continuous_one (m n:ℕ) (i:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f) :
    Continuous (cov (magneticC m n) i f) := by
  have hd : Continuous (pD i f) :=
    (hf.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  exact hd.add ((magneticC_contDiff m n i).continuous.smul hf.continuous)

theorem D_continuous_one (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f) :
    Continuous (D m n i j f) := by
  exact ((gammaCLM i).continuous.comp (cov_continuous_one m n i f hf)).add
    ((gammaCLM j).continuous.comp (cov_continuous_one m n j f hf))

theorem descend_cov_continuous (m n:ℕ) (i:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    Continuous (descend (cov (magneticC m n) i f)) :=
  descend_continuous _ (cov_continuous_one m n i f hf)
    (cov_periodic_y m n i 1 (Or.inl rfl) f (hf.differentiable (by norm_num)) h1)
    (cov_periodic_y m n i 3 (Or.inr rfl) f (hf.differentiable (by norm_num)) h3)

theorem descend_D_continuous (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    Continuous (descend (D m n i j f)) :=
  descend_continuous _ (D_continuous_one m n i j f hf)
    (D_periodic_y m n i j 1 (Or.inl rfl) f (hf.differentiable (by norm_num)) h1)
    (D_periodic_y m n i j 3 (Or.inr rfl) f (hf.differentiable (by norm_num)) h3)

theorem descend_gamma (i:Fin 4) (f:MagCoord→Spin) (z:HaarRect) :
    descend (fun x=>gamma i (f x)) z=gamma i (descend f z) := rfl

theorem descend_D_eq (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (z:HaarRect) :
    descend (D m n i j f) z=
      gamma i (descend (cov (magneticC m n) i f) z)+
      gamma j (descend (cov (magneticC m n) j f) z) := rfl

/-- One physical gamma-covariant derivative is skew symmetric on the
actual four-dimensional Haar product under its original matching seam. -/
theorem cover_gamma_green (m n:ℕ) (i:Fin 4) (f g:MagCoord→Spin)
    (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g)
    (hf1:∀ x,f (x+e 1)=f x) (hf3:∀ x,f (x+e 3)=f x)
    (hg1:∀ x,g (x+e 1)=g x) (hg3:∀ x,g (x+e 3)=g x)
    (hf0:i=0→∀ x,f (x+e 0)=phase m n 0 x • f x)
    (hg0:i=0→∀ x,g (x+e 0)=phase m n 0 x • g x)
    (hf2:i=2→∀ x,f (x+e 2)=phase m n 2 x • f x)
    (hg2:i=2→∀ x,g (x+e 2)=phase m n 2 x • g x) :
    (∫ z,⟪gamma i (descend (cov (magneticC m n) i f) z),descend g z⟫_ℂ ∂(magMeasure.prod magMeasure)) =
      -(∫ z,⟪descend f z,gamma i (descend (cov (magneticC m n) i g) z)⟫_ℂ ∂(magMeasure.prod magMeasure)) := by
  let G : MagCoord→Spin := fun x=>gamma i (g x)
  have hG : ContDiff ℝ 1 G := ((gammaCLM i).restrictScalars ℝ).contDiff.comp hg
  have hG1 (x:MagCoord) : G (x+e 1)=G x := by unfold G; rw [hg1]
  have hG3 (x:MagCoord) : G (x+e 3)=G x := by unfold G; rw [hg3]
  have hG0 : i=0→∀ x,G (x+e 0)=phase m n 0 x • G x := by intro hi x; unfold G; rw [hg0 hi,gamma_smul]
  have hG2 : i=2→∀ x,G (x+e 2)=phase m n 2 x • G x := by intro hi x; unfold G; rw [hg2 hi,gamma_smul]
  have h := cover_cov_green m n i f G hf hG hf1 hf3 hG1 hG3 hf0 hG0 hf2 hG2
  have he : cov (magneticC m n) i G=fun x=>gamma i (cov (magneticC m n) i g x) := by
    funext x
    exact cov_gamma m n i i g x ((hg.differentiable (by norm_num)) x)
  rw [he] at h
  unfold G at h
  simp_rw [descend_gamma] at h
  simp_rw [gamma_hermitian i]
  exact h

/-- Sum of the two genuine coordinate Green identities gives the full
other-plane Dirac Green relation on the same Haar measure. -/
theorem cover_D_green (m n:ℕ) (i j:Fin 4) (f g:MagCoord→Spin)
    (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g)
    (hf1:∀ x,f (x+e 1)=f x) (hf3:∀ x,f (x+e 3)=f x)
    (hg1:∀ x,g (x+e 1)=g x) (hg3:∀ x,g (x+e 3)=g x)
    (hf0:(i=0∨j=0)→∀ x,f (x+e 0)=phase m n 0 x • f x)
    (hg0:(i=0∨j=0)→∀ x,g (x+e 0)=phase m n 0 x • g x)
    (hf2:(i=2∨j=2)→∀ x,f (x+e 2)=phase m n 2 x • f x)
    (hg2:(i=2∨j=2)→∀ x,g (x+e 2)=phase m n 2 x • g x) :
    (∫ z,⟪descend (D m n i j f) z,descend g z⟫_ℂ ∂(magMeasure.prod magMeasure)) =
      -(∫ z,⟪descend f z,descend (D m n i j g) z⟫_ℂ ∂(magMeasure.prod magMeasure)) := by
  letI := magMeasure_finite
  have hF := descend_continuous f hf.continuous hf1 hf3
  have hG := descend_continuous g hg.continuous hg1 hg3
  have hL (k:Fin 4) : Integrable (fun z=>⟪gamma k (descend (cov (magneticC m n) k f) z),descend g z⟫_ℂ)
      (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 1 _ (((gammaCLM k).continuous.comp
      (descend_cov_continuous m n k f hf hf1 hf3)).inner hG)).integrable (by norm_num)
  have hR (k:Fin 4) : Integrable (fun z=>⟪descend f z,gamma k (descend (cov (magneticC m n) k g) z)⟫_ℂ)
      (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 1 _ (hF.inner ((gammaCLM k).continuous.comp
      (descend_cov_continuous m n k g hg hg1 hg3)))).integrable (by norm_num)
  have hi := cover_gamma_green m n i f g hf hg hf1 hf3 hg1 hg3
    (fun h=>hf0 (Or.inl h)) (fun h=>hg0 (Or.inl h)) (fun h=>hf2 (Or.inl h)) (fun h=>hg2 (Or.inl h))
  have hj := cover_gamma_green m n j f g hf hg hf1 hf3 hg1 hg3
    (fun h=>hf0 (Or.inr h)) (fun h=>hg0 (Or.inr h)) (fun h=>hf2 (Or.inr h)) (fun h=>hg2 (Or.inr h))
  simp_rw [descend_D_eq,inner_add_left,inner_add_right]
  rw [integral_add (hL i) (hL j),integral_add (hR i) (hR j),hi,hj,neg_add]

end
end XuGap.MagneticDiracGreen947
#print axioms XuGap.MagneticDiracGreen947.cov_continuous_one
#print axioms XuGap.MagneticDiracGreen947.D_continuous_one
#print axioms XuGap.MagneticDiracGreen947.descend_cov_continuous
#print axioms XuGap.MagneticDiracGreen947.descend_D_continuous
#print axioms XuGap.MagneticDiracGreen947.descend_gamma
#print axioms XuGap.MagneticDiracGreen947.descend_D_eq
#print axioms XuGap.MagneticDiracGreen947.cover_gamma_green
#print axioms XuGap.MagneticDiracGreen947.cover_D_green
