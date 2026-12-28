import XuGap.MagneticRealPlaneFloor947
import XuGap.MagneticProductKernelBound947
namespace XuGap.MagneticJointPlaneFloor947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticSectionHilbert947 XuGap.MagneticProductFrame947
open XuGap.MagneticProjectedKernel947 XuGap.MagneticKernelProjection947 XuGap.MagneticJointProjection947
open XuGap.MagneticLandauFubini947 XuGap.MagneticLandauFiniteFubini947
open XuGap.MagneticBoundedKernel947 XuGap.MagneticProductKernelBound947
open XuGap.MagneticLandauNormIdentity947 XuGap.MagneticMeasureBounds947
open XuGap.MagneticRealPlaneFloor947 XuGap.MagneticTwoPlaneGap947 XuGap.MagneticCovariantFourier947
abbrev Rect := ℝ×UnitAddCircle
abbrev Joint := Rect×Rect

theorem normalized_frame_bound (m:ℕ) (hm:0 < m) :
    ∃ C:ℝ,0≤C ∧ ∀ r:Fin m,∀ z,‖φ m hm r z‖≤C := by
  have h (r:Fin m) : ∃ C:ℝ,0≤C ∧ ∀ z,‖φ m hm r z‖≤C := by
    apply plane_periodic_norm_bound _ (normalizedSection m hm r).2.1
    intro x y
    change ‖(normalizedSection m hm r).1 (x+1,y)‖=_
    rw [(normalizedSection m hm r).2.2,norm_mul]
    simp [fourier_norm]
  choose C hC0 hC using h
  refine ⟨∑ r,C r,Finset.sum_nonneg (fun r _=>hC0 r),?_⟩
  intro r z
  exact (hC r z).trans (Finset.single_le_sum (fun r _=>hC0 r) (Finset.mem_univ r))

/-- Actual scalar slice data; four-dimensional cover derivatives will
construct these fields, rather than assuming a new joint graph domain. -/
structure LeftData (m:ℕ) where
  u : Joint→ℂ
  ux : Joint→ℂ
  uy : Joint→ℂ
  hu : Continuous u
  hux : Continuous ux
  huy : Continuous uy
  seam : ∀ x y z,u ((x+1,y),z)=fourier (m:ℤ) y*u ((x,y),z)
  xDeriv : ∀ x y z,HasDerivAt (fun t:ℝ=>u ((t,y),z)) (ux ((x,y),z)) x
  yDeriv : ∀ (x y:ℝ) z,HasDerivAt (fun t:ℝ=>u ((x,(t:UnitAddCircle)),z))
    (uy ((x,(y:UnitAddCircle)),z)) y

def leftSlice (m:ℕ) (d:LeftData m) (z:Rect) : sectionSpace m :=
  ⟨fun w=>d.u (w,z),d.hu.comp (continuous_id.prodMk continuous_const),fun x y=>d.seam x y z⟩

def leftEnergy (m:ℕ) (s:ℝ) (d:LeftData m) (z:Joint) : ℂ :=
  firstOrder m s (fun x y=>d.u ((x,y),z.2))
    (fun x y=>d.ux ((x,y),z.2)) (fun x y=>d.uy ((x,y),z.2)) z.1.1 z.1.2

theorem leftEnergy_continuous (m:ℕ) (s:ℝ) (d:LeftData m) : Continuous (leftEnergy m s d) := by
  unfold leftEnergy firstOrder covY
  exact (continuous_const.mul d.hux).add
    (continuous_const.mul (d.huy.sub ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))).mul d.hu)))

/-- Actual joint Fubini for the positive occupancy after subtracting
the finite physical ground kernel, with no exceptional fiber assumption. -/
theorem left_positive_joint_floor (m:ℕ) (hm:0 < m) (d:LeftData m)
    (A:ℝ) (hA:∀ z,‖d.u z‖≤A) :
    planeFloor m*(∫ z,‖d.u z-leftGroundFinite magMeasure (φ m hm) d.u z‖^2 ∂(magMeasure.prod magMeasure)) ≤
      ∫ z,‖leftEnergy m 1 d z‖^2 ∂(magMeasure.prod magMeasure) := by
  letI := magMeasure_finite
  obtain ⟨C,hC,hb⟩ := normalized_frame_bound m hm
  have hφ (r:Fin m) : Measurable (φ m hm r) := (normalizedSection m hm r).2.1.measurable
  have hu2 := continuous_product_memLp 2 d.u d.hu
  have hP : MemLp (leftGroundFinite magMeasure (φ m hm) d.u) 2 (magMeasure.prod magMeasure) :=
    MemLp.of_bound (left_measurable magMeasure (φ m hm) hφ d.u d.hu.measurable).aestronglyMeasurable _
      (Filter.Eventually.of_forall (left_bound magMeasure (φ m hm) d.u C A hC hb hA))
  have hL := (hu2.sub hP).integrable_norm_pow (by norm_num)
  have hR := (continuous_product_memLp 2 _ (leftEnergy_continuous m 1 d)).integrable_norm_pow (by norm_num)
  change Integrable (fun z=>‖d.u z-leftGroundFinite magMeasure (φ m hm) d.u z‖^2) (magMeasure.prod magMeasure) at hL
  rw [integral_prod_symm _ hL,integral_prod_symm _ hR,←integral_const_mul]
  apply integral_mono_ae (hL.integral_prod_right.const_mul _) hR.integral_prod_right
  filter_upwards [] with z
  have h := positive_plane_real_floor m hm (leftSlice m d z) (fun w=>d.ux (w,z)) (fun w=>d.uy (w,z))
    (d.hux.comp (continuous_id.prodMk continuous_const))
    (d.huy.comp (continuous_id.prodMk continuous_const))
    (fun x y=>d.xDeriv x y z) (fun x y=>d.yDeriv x y z)
  change planeFloor m*(∫ w,‖d.u (w,z)-leftGroundFinite magMeasure (φ m hm) d.u (w,z)‖^2 ∂magMeasure) ≤
    ∫ w,‖leftEnergy m 1 d (w,z)‖^2 ∂magMeasure
  simp_rw [leftKernel_eq]
  exact h

/-- Actual joint Fubini for the adjoint occupancy (zero ground kernel). -/
theorem left_negative_joint_floor (m:ℕ) (hm:0 < m) (d:LeftData m) :
    planeFloor m*(∫ z,‖d.u z‖^2 ∂(magMeasure.prod magMeasure)) ≤
      ∫ z,‖leftEnergy m (-1) d z‖^2 ∂(magMeasure.prod magMeasure) := by
  letI := magMeasure_finite
  have hL := (continuous_product_memLp 2 d.u d.hu).integrable_norm_pow (by norm_num)
  have hR := (continuous_product_memLp 2 _ (leftEnergy_continuous m (-1) d)).integrable_norm_pow (by norm_num)
  rw [integral_prod_symm _ hL,integral_prod_symm _ hR,←integral_const_mul]
  apply integral_mono_ae (hL.integral_prod_right.const_mul _) hR.integral_prod_right
  filter_upwards [] with z
  exact negative_plane_real_floor m hm (leftSlice m d z) (fun w=>d.ux (w,z)) (fun w=>d.uy (w,z))
    (d.hux.comp (continuous_id.prodMk continuous_const))
    (d.huy.comp (continuous_id.prodMk continuous_const))
    (fun x y=>d.xDeriv x y z) (fun x y=>d.yDeriv x y z)

/-- Right-plane data is exactly the same left chart with reversed
spectator order. This identifies the physical right kernel by actual
measure-preserving product swap, not a new field. -/
theorem right_positive_joint_floor (m:ℕ) (hm:0 < m) (d:LeftData m)
    (A:ℝ) (hA:∀ z,‖d.u z‖≤A) :
    planeFloor m*(∫ z,‖d.u z.swap-rightGroundFinite magMeasure (φ m hm) (fun w=>d.u w.swap) z‖^2
      ∂(magMeasure.prod magMeasure)) ≤
      ∫ z,‖leftEnergy m 1 d z.swap‖^2 ∂(magMeasure.prod magMeasure) := by
  letI := magMeasure_finite
  have he (z:Joint) : rightGroundFinite magMeasure (φ m hm) (fun w=>d.u w.swap) z =
      leftGroundFinite magMeasure (φ m hm) d.u z.swap := rfl
  simp_rw [he]
  rw [integral_prod_swap (fun z:Joint=>‖d.u z-leftGroundFinite magMeasure (φ m hm) d.u z‖^2),
    integral_prod_swap (fun z:Joint=>‖leftEnergy m 1 d z‖^2)]
  exact left_positive_joint_floor m hm d A hA

theorem right_negative_joint_floor (m:ℕ) (hm:0 < m) (d:LeftData m) :
    planeFloor m*(∫ z,‖d.u z.swap‖^2 ∂(magMeasure.prod magMeasure)) ≤
      ∫ z,‖leftEnergy m (-1) d z.swap‖^2 ∂(magMeasure.prod magMeasure) := by
  letI := magMeasure_finite
  rw [integral_prod_swap (fun z:Joint=>‖d.u z‖^2),integral_prod_swap (fun z:Joint=>‖leftEnergy m (-1) d z‖^2)]
  exact left_negative_joint_floor m hm d

end
end XuGap.MagneticJointPlaneFloor947
#print axioms XuGap.MagneticJointPlaneFloor947.normalized_frame_bound
#print axioms XuGap.MagneticJointPlaneFloor947.leftEnergy_continuous
#print axioms XuGap.MagneticJointPlaneFloor947.left_positive_joint_floor
#print axioms XuGap.MagneticJointPlaneFloor947.left_negative_joint_floor
#print axioms XuGap.MagneticJointPlaneFloor947.right_positive_joint_floor
#print axioms XuGap.MagneticJointPlaneFloor947.right_negative_joint_floor
