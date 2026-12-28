import XuGap.MagneticGroundNull947
import XuGap.MagneticNegativeProductFloor947
namespace XuGap.MagneticGroundFrameActual947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticDiracSpinEnergy947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticNegativeFlux947 XuGap.MagneticCoverDescent947 XuGap.MagneticPhysicalSeam947
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticProductFrame947
open XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

theorem spinJ_positive_cov (m n:ℕ) (i:Fin 4) (f:MagCoord→Spin) (x:MagCoord)
    (hf:DifferentiableAt ℝ f x) :
    cov (negativeC m n) i (spinJ ∘ f) x=spinJ (cov (magneticC m n) i f x) := by
  unfold cov negativeC
  rw [spinJ_partial f i x hf,spinJ_add,spinJ_smul]
  rfl

theorem spinJ_positive_D (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (x:MagCoord)
    (hf:DifferentiableAt ℝ f x) :
    negativeD m n i j (spinJ ∘ f) x=spinJ (D m n i j f x) := by
  unfold negativeD D
  rw [spinJ_positive_cov m n i f x hf,spinJ_positive_cov m n j f x hf,spinJ_add,spinJ_gamma,spinJ_gamma]

theorem spinJ_positive_seam (m n:ℕ) (f:MagCoord→Spin)
    (hs:∀ k x,f (x+e k)=phase m n k x • f x) :
    ∀ k x,(spinJ ∘ f) (x+e k)=negativePhase m n k x • (spinJ ∘ f) x := by
  intro k x
  unfold Function.comp negativePhase
  rw [hs,spinJ_smul]

def negativeGroundCover (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) : MagCoord→Spin :=
  spinJ ∘ positiveGroundCover m n hm hn p

theorem negativeGroundCover_contDiff_two (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    ContDiff ℝ 2 (negativeGroundCover m n hm hn p) :=
  (spinJ_contDiff 2).comp (positiveGroundCover_contDiff_two m n hm hn p)

theorem negativeGroundCover_seam (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    ∀ k x,negativeGroundCover m n hm hn p (x+e k)=negativePhase m n k x • negativeGroundCover m n hm hn p x :=
  spinJ_positive_seam m n (positiveGroundCover m n hm hn p) (positiveGroundCover_seam m n hm hn p)

theorem negativeGroundCover_null (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) (x:MagCoord) :
    negativeD m n 0 1 (negativeGroundCover m n hm hn p) x=0 ∧
      negativeD m n 2 3 (negativeGroundCover m n hm hn p) x=0 := by
  have hd := (positiveGroundCover_contDiff_two m n hm hn p).differentiable (by norm_num) x
  have h := positiveGroundCover_null m n hm hn p x
  unfold negativeGroundCover
  rw [spinJ_positive_D m n 0 1 _ x hd,spinJ_positive_D m n 2 3 _ x hd,h.1,h.2]
  have hz : spinJ (0:Spin)=0 := by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [spinJ]
  exact ⟨hz,hz⟩

def positiveSpinRow (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) (z:HaarRect) : Spin :=
  spin0Embed (tensorRow m n hm hn p z)

def negativeSpinRow (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) (z:HaarRect) : Spin :=
  spinJ (positiveSpinRow m n hm hn p z)

theorem positiveSpinRow_memLp (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    MemLp (positiveSpinRow m n hm hn p) 2 (magMeasure.prod magMeasure) := by
  have he : positiveSpinRow m n hm hn p=descend (positiveGroundCover m n hm hn p) := by
    funext z
    exact (positiveGroundCover_descend m n hm hn p z).symm
  rw [he]
  apply continuous_product_memLp
  apply descend_continuous
  · exact (positiveGroundCover_contDiff_two m n hm hn p).continuous
  · intro x; simpa [phase] using positiveGroundCover_seam m n hm hn p 1 x
  · intro x; simpa [phase] using positiveGroundCover_seam m n hm hn p 3 x

theorem negativeSpinRow_memLp (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    MemLp (negativeSpinRow m n hm hn p) 2 (magMeasure.prod magMeasure) := by
  have he : negativeSpinRow m n hm hn p=descend (negativeGroundCover m n hm hn p) := by
    funext z
    unfold negativeSpinRow negativeGroundCover
    change spinJ (positiveSpinRow m n hm hn p z)=spinJ (descend (positiveGroundCover m n hm hn p) z)
    rw [positiveGroundCover_descend]
    rfl
  rw [he]
  apply continuous_product_memLp
  apply descend_continuous
  · exact (negativeGroundCover_contDiff_two m n hm hn p).continuous
  · intro x; simpa [negativePhase,phase] using negativeGroundCover_seam m n hm hn p 1 x
  · intro x; simpa [negativePhase,phase] using negativeGroundCover_seam m n hm hn p 3 x

def positiveSpinVector (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    Lp Spin 2 (magMeasure.prod magMeasure) :=
  (positiveSpinRow_memLp m n hm hn p).toLp (positiveSpinRow m n hm hn p)

def negativeSpinVector (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    Lp Spin 2 (magMeasure.prod magMeasure) :=
  (negativeSpinRow_memLp m n hm hn p).toLp (negativeSpinRow m n hm hn p)

/-- Actual normalized charged lower frame in the physical spin Hilbert
space, not a separate scalar or formal tensor rank. -/
theorem positiveSpinFrame_orthonormal (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    Orthonormal ℂ (positiveSpinVector m n hm hn) := by
  rw [orthonormal_iff_ite]
  intro p q
  have h := (orthonormal_iff_ite.mp (tensorFrame_orthonormal m n hm hn)) p q
  rw [L2.inner_def] at h ⊢
  have he : (∫ z,⟪positiveSpinVector m n hm hn p z,positiveSpinVector m n hm hn q z⟫_ℂ
      ∂(magMeasure.prod magMeasure)) =
      ∫ z,⟪tensorVector m n hm hn p z,tensorVector m n hm hn q z⟫_ℂ ∂(magMeasure.prod magMeasure) := by
    apply integral_congr_ae
    filter_upwards [(positiveSpinRow_memLp m n hm hn p).coeFn_toLp,
      (positiveSpinRow_memLp m n hm hn q).coeFn_toLp,
      (tensorRow_memLp m n hm hn p).coeFn_toLp,(tensorRow_memLp m n hm hn q).coeFn_toLp]
      with z hp hq hp' hq'
    unfold positiveSpinVector tensorVector
    rw [hp,hq,hp',hq']
    exact spin0Embed.inner_map_map _ _
  exact he.trans h

theorem negativeSpinFrame_orthonormal (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    Orthonormal ℂ (negativeSpinVector m n hm hn) := by
  rw [orthonormal_iff_ite]
  intro p q
  have h := (orthonormal_iff_ite.mp (positiveSpinFrame_orthonormal m n hm hn)) p q
  rw [L2.inner_def] at h ⊢
  have he : (∫ z,⟪negativeSpinVector m n hm hn p z,negativeSpinVector m n hm hn q z⟫_ℂ
      ∂(magMeasure.prod magMeasure)) =
      ∫ z,star ⟪positiveSpinVector m n hm hn p z,positiveSpinVector m n hm hn q z⟫_ℂ ∂(magMeasure.prod magMeasure) := by
    apply integral_congr_ae
    filter_upwards [(negativeSpinRow_memLp m n hm hn p).coeFn_toLp,
      (negativeSpinRow_memLp m n hm hn q).coeFn_toLp,
      (positiveSpinRow_memLp m n hm hn p).coeFn_toLp,(positiveSpinRow_memLp m n hm hn q).coeFn_toLp]
      with z hp hq hp' hq'
    unfold negativeSpinVector positiveSpinVector
    rw [hp,hq,hp',hq']
    exact spinJ_inner _ _
  rw [he]
  change (∫ z,starRingEnd ℂ (⟪positiveSpinVector m n hm hn p z,positiveSpinVector m n hm hn q z⟫_ℂ)
    ∂(magMeasure.prod magMeasure))=_
  rw [integral_conj,h]
  split_ifs <;> simp

theorem positiveSpinFrame_finrank (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (positiveSpinVector m n hm hn)))=m*n := by
  rw [finrank_span_eq_card (positiveSpinFrame_orthonormal m n hm hn).linearIndependent]
  simp

theorem negativeSpinFrame_finrank (m n:ℕ) (hm:0 < m) (hn:0 < n) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (negativeSpinVector m n hm hn)))=m*n := by
  rw [finrank_span_eq_card (negativeSpinFrame_orthonormal m n hm hn).linearIndependent]
  simp

end
end XuGap.MagneticGroundFrameActual947
#print axioms XuGap.MagneticGroundFrameActual947.spinJ_positive_cov
#print axioms XuGap.MagneticGroundFrameActual947.spinJ_positive_D
#print axioms XuGap.MagneticGroundFrameActual947.spinJ_positive_seam
#print axioms XuGap.MagneticGroundFrameActual947.negativeGroundCover_contDiff_two
#print axioms XuGap.MagneticGroundFrameActual947.negativeGroundCover_seam
#print axioms XuGap.MagneticGroundFrameActual947.negativeGroundCover_null
#print axioms XuGap.MagneticGroundFrameActual947.positiveSpinRow_memLp
#print axioms XuGap.MagneticGroundFrameActual947.negativeSpinRow_memLp
#print axioms XuGap.MagneticGroundFrameActual947.positiveSpinFrame_orthonormal
#print axioms XuGap.MagneticGroundFrameActual947.negativeSpinFrame_orthonormal
#print axioms XuGap.MagneticGroundFrameActual947.positiveSpinFrame_finrank
#print axioms XuGap.MagneticGroundFrameActual947.negativeSpinFrame_finrank
