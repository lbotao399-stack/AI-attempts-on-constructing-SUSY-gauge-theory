import XuGap.MagneticSpinComponentEnergy947
import XuGap.MagneticProductFrame947
import XuGap.MagneticTensorKernel947
import XuGap.MagneticPhysicalEnergy947
namespace XuGap.MagneticPhysicalProductFloor947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCoverDescent947 XuGap.MagneticPhysicalSeam947 XuGap.MagneticPhysicalEnergy947
open XuGap.MagneticPhysicalScalarSlices947 XuGap.MagneticSpinComponentEnergy947
open XuGap.MagneticJointPlaneFloor947 XuGap.MagneticRealPlaneFloor947
open XuGap.MagneticSectionHilbert947 XuGap.MagneticProductFrame947 XuGap.MagneticProjectedKernel947
open XuGap.MagneticLandauFiniteFubini947 XuGap.MagneticProductKernelBound947 XuGap.MagneticTensorKernel947
open XuGap.MagneticKernelProjection947 XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

def commonGround (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin) (z:HaarRect) : ℂ :=
  leftGroundFinite magMeasure (φ m hm) (rightGroundFinite magMeasure (φ n hn) (scalar f 0)) z

def groundSpin (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin) (z:HaarRect) : Spin :=
  !₂[commonGround m n hm hn f z,0,0,0]

theorem commonGround_tensor (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin)
    (hf:Continuous f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) (z:HaarRect) :
    commonGround m n hm hn f z =
      kernelProj (magMeasure.prod magMeasure) (tensorRow m n hm hn) (scalar f 0) z := by
  letI := magMeasure_finite
  obtain ⟨C,hC,hb⟩ := normalized_frame_bound m hm
  obtain ⟨D,_,hd⟩ := normalized_frame_bound n hn
  obtain ⟨A,_,ha⟩ := physical_scalar_bound m n f 0 hf hs
  have hψ (i:Fin m) : Measurable (φ m hm i) := (normalizedSection m hm i).2.1.measurable
  have hχ (j:Fin n) : Measurable (φ n hn j) := (normalizedSection n hn j).2.1.measurable
  have hfm := (scalar_continuous f 0 hf
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)).measurable
  exact bounded_common_kernel_tensor_eq magMeasure magMeasure (φ m hm) (φ n hn)
    (scalar f 0) hψ hχ hfm C D A hC hb hd ha z

def scalarMass (f:MagCoord→Spin) (k:Fin 4) : ℝ :=
  ∫ z,‖scalar f k z‖^2 ∂(magMeasure.prod magMeasure)

def commonResidualMass (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin) : ℝ :=
  ∫ z,‖scalar f 0 z-commonGround m n hm hn f z‖^2 ∂(magMeasure.prod magMeasure)

theorem commonGround_memLp (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin)
    (hf:Continuous f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) :
    MemLp (commonGround m n hm hn f) 2 (magMeasure.prod magMeasure) := by
  have he : commonGround m n hm hn f =
      kernelProj (magMeasure.prod magMeasure) (tensorRow m n hm hn) (scalar f 0) := by
    funext z
    exact commonGround_tensor m n hm hn f hf hs z
  rw [he]
  exact kernelProj_memLp _ _ _ (tensorRow_memLp m n hm hn)

/-- Actual norm of the common magnetic complement, with the common
ground kernel only in spin slot 0. -/
theorem physical_complement_norm (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin)
    (hf:Continuous f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) :
    (∫ z,‖descend f z-groundSpin m n hm hn f z‖^2 ∂(magMeasure.prod magMeasure)) =
      commonResidualMass m n hm hn f+scalarMass f 1+scalarMass f 2+scalarMass f 3 := by
  have h2 (k:Fin 4) := continuous_product_memLp 2 _ (scalar_continuous f k hf
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x))
  have hI (k:Fin 4) := (h2 k).integrable_norm_pow (by norm_num)
  have hR := ((h2 0).sub (commonGround_memLp m n hm hn f hf hs)).integrable_norm_pow (by norm_num)
  have he (z:HaarRect) : ‖descend f z-groundSpin m n hm hn f z‖^2 =
      ‖scalar f 0 z-commonGround m n hm hn f z‖^2+‖scalar f 1 z‖^2+
        ‖scalar f 2 z‖^2+‖scalar f 3 z‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_four,groundSpin,scalar,PiLp.sub_apply]
  simp_rw [he]
  exact integral_four_add _ _ _ _ hR (hI 1) (hI 2) (hI 3)

/-- Exact smooth positive-flux four-dimensional reference gap above
the common physical tensor-frame kernel. All original C² cover seam
data suffice. No separate fiber/domain, projection-orthogonality,
Green, or joint integrability premise remains. -/
theorem physical_product_floor (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin)
    (hf:ContDiff ℝ 2 f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) :
    min (planeFloor m) (planeFloor n) *
      (∫ z,‖descend f z-groundSpin m n hm hn f z‖^2 ∂(magMeasure.prod magMeasure)) ≤
      ∫ z,‖descend (D m n 0 1 f) z+descend (D m n 2 3 f) z‖^2 ∂(magMeasure.prod magMeasure) := by
  letI := magMeasure_finite
  let g := min (planeFloor m) (planeFloor n)
  have hg : 0≤g := le_min (by unfold planeFloor; positivity) (by unfold planeFloor; positivity)
  have hgm : g≤planeFloor m := min_le_left _ _
  have hgn : g≤planeFloor n := min_le_right _ _
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨C,hC,hb⟩ := normalized_frame_bound m hm
  obtain ⟨D,hD,hd⟩ := normalized_frame_bound n hn
  obtain ⟨A,_,ha⟩ := physical_scalar_bound m n f 0 hf.continuous hs
  have hψ (i:Fin m) : Measurable (φ m hm i) := (normalizedSection m hm i).2.1.measurable
  have hχ (j:Fin n) : Measurable (φ n hn j) := (normalizedSection n hn j).2.1.measurable
  have hfm := (scalar_continuous f 0 hf.continuous
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)).measurable
  have hP := bounded_product_projection_bound magMeasure magMeasure (φ m hm) (φ n hn) hψ hχ
    (fun i=>section_memLp m (normalizedSection m hm i)) (projected_kernel_frame_orth m hm)
    (scalar f 0) hfm C D A hC hD hb hd ha
  let l0 := ∫ z,‖scalar f 0 z-leftGroundFinite magMeasure (φ m hm) (scalar f 0) z‖^2 ∂(magMeasure.prod magMeasure)
  let r0 := ∫ z,‖scalar f 0 z-rightGroundFinite magMeasure (φ n hn) (scalar f 0) z‖^2 ∂(magMeasure.prod magMeasure)
  have hP' : commonResidualMass m n hm hn f≤l0+r0 := hP
  have hL0 : planeFloor m*l0≤LE m n f hf' hs 0 1 :=
    left_positive_joint_floor m hm (physicalLeftData m n f 0 hf' hs) A ha
  have hR0 : planeFloor n*r0≤RE m n f hf' hs 0 1 :=
    right_positive_joint_floor n hn (physicalRightData m n f 0 hf' hs) A (fun z=>ha z.swap)
  have h0 : g*commonResidualMass m n hm hn f≤LE m n f hf' hs 0 1+RE m n f hf' hs 0 1 := by
    have ha1 := mul_le_mul_of_nonneg_left hP' hg
    have ha2 := mul_le_mul_of_nonneg_right hgm (show 0≤l0 from integral_nonneg (fun _=>sq_nonneg _))
    have ha3 := mul_le_mul_of_nonneg_right hgn (show 0≤r0 from integral_nonneg (fun _=>sq_nonneg _))
    linarith
  have h1a : planeFloor n*scalarMass f 1≤RE m n f hf' hs 1 (-1) :=
    right_negative_joint_floor n hn (physicalRightData m n f 1 hf' hs)
  have h2a : planeFloor m*scalarMass f 2≤LE m n f hf' hs 2 (-1) :=
    left_negative_joint_floor m hm (physicalLeftData m n f 2 hf' hs)
  have h3a : planeFloor m*scalarMass f 3≤LE m n f hf' hs 3 (-1) :=
    left_negative_joint_floor m hm (physicalLeftData m n f 3 hf' hs)
  have h1 := (mul_le_mul_of_nonneg_right hgn (show 0≤scalarMass f 1 from integral_nonneg (fun _=>sq_nonneg _))).trans h1a
  have h2 := (mul_le_mul_of_nonneg_right hgm (show 0≤scalarMass f 2 from integral_nonneg (fun _=>sq_nonneg _))).trans h2a
  have h3 := (mul_le_mul_of_nonneg_right hgm (show 0≤scalarMass f 3 from integral_nonneg (fun _=>sq_nonneg _))).trans h3a
  rw [physical_complement_norm m n hm hn f hf.continuous hs,
    physical_dirac_energy m n f hf hs,L_integral_components m n f hf' hs,R_integral_components m n f hf' hs]
  change g*(commonResidualMass m n hm hn f+scalarMass f 1+scalarMass f 2+scalarMass f 3)≤_
  linarith [LE_nonneg m n f hf' hs 1 1,RE_nonneg m n f hf' hs 2 1,RE_nonneg m n f hf' hs 3 (-1)]

end
end XuGap.MagneticPhysicalProductFloor947
#print axioms XuGap.MagneticPhysicalProductFloor947.commonGround_tensor
#print axioms XuGap.MagneticPhysicalProductFloor947.commonGround_memLp
#print axioms XuGap.MagneticPhysicalProductFloor947.physical_complement_norm
#print axioms XuGap.MagneticPhysicalProductFloor947.physical_product_floor
