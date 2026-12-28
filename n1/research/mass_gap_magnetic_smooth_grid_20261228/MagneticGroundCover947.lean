import XuGap.MagneticThetaJointDiff947
import XuGap.MagneticPhysicalProductFloor947
namespace XuGap.MagneticGroundCover947
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticCoverDescent947 XuGap.MagneticPhysicalSeam947
open XuGap.MagneticTheta947 XuGap.MagneticThetaJointDiff947 XuGap.MagneticGroundFrame947
open XuGap.MagneticGroundProjection947 XuGap.MagneticProductFrame947 XuGap.MagneticSectionHilbert947

/-- One fixed literal spin slot, as a complex linear isometry. -/
def spin0Embed : ℂ→ₗᵢ[ℂ]Spin where
  toLinearMap := {
    toFun:=fun a=>!₂[a,0,0,0]
    map_add':=by intro a b; apply PiLp.ext; intro k; fin_cases k <;> simp
    map_smul':=by intro c a; apply PiLp.ext; intro k; fin_cases k <;> simp }
  norm_map':=by
    intro a
    change ‖(!₂[a,0,0,0]:Spin)‖=‖a‖
    have h : ‖(!₂[a,0,0,0]:Spin)‖^2=‖a‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_four]
    nlinarith [norm_nonneg (!₂[a,0,0,0]:Spin),norm_nonneg a]

theorem φ_lift_contDiff_two (m:ℕ) (hm:0 < m) (r:Fin m) :
    ContDiff ℝ 2 (fun z:ℝ×ℝ=>φ m hm r (z.1,(z.2:UnitAddCircle))) := by
  have h := theta_joint_contDiff_two m hm (amplitude m r) 1 (amplitude_bound m r)
  let c : ℂ := (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ)
  have he (z:ℝ×ℝ) : φ m hm r (z.1,(z.2:UnitAddCircle))=c*theta m (amplitude m r) z.1 z.2 := by
    change c*ground m r z.1 (z.2:UnitAddCircle)=_
    rw [ground_theta_lift m hm]
  simp_rw [he]
  exact contDiff_const.mul h

def normalizedTheta (m:ℕ) (r:Fin m) (z:ℝ×ℝ) : ℂ :=
  (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ)*theta m (amplitude m r) z.1 z.2

theorem normalizedTheta_contDiff_two (m:ℕ) (hm:0 < m) (r:Fin m) :
    ContDiff ℝ 2 (normalizedTheta m r) :=
  contDiff_const.mul (theta_joint_contDiff_two m hm (amplitude m r) 1 (amplitude_bound m r))

theorem normalizedTheta_eq (m:ℕ) (hm:0 < m) (r:Fin m) (x y:ℝ) :
    normalizedTheta m r (x,y)=φ m hm r (x,(y:UnitAddCircle)) := by
  unfold normalizedTheta
  change _ = (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ)*ground m r x (y:UnitAddCircle)
  rw [ground_theta_lift m hm]

/-- The literal normalized θ×θ ground frame lifted to the actual
four-dimensional real magnetic cover, in physical spin slot0. -/
def positiveGroundCover (m n:ℕ) (_hm:0 < m) (_hn:0 < n) (p:Fin m×Fin n) (x:MagCoord) : Spin :=
  spin0Embed (normalizedTheta m p.1 (x 0,x 1)*normalizedTheta n p.2 (x 2,x 3))

theorem positiveGroundCover_tensor (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) (x:MagCoord) :
    positiveGroundCover m n hm hn p x=spin0Embed (tensorRow m n hm hn p (chart x)) := by
  unfold positiveGroundCover tensorRow chart
  rw [normalizedTheta_eq m hm,normalizedTheta_eq n hn]

theorem positiveGroundCover_contDiff_two (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    ContDiff ℝ 2 (positiveGroundCover m n hm hn p) := by
  have hpair (i j:Fin 4) : ContDiff ℝ 2 (fun x:MagCoord=>(x i,x j)) :=
    (contDiff_apply ℝ ℝ i).prodMk (contDiff_apply ℝ ℝ j)
  have hL : ContDiff ℝ 2 (fun x:MagCoord=>normalizedTheta m p.1 (x 0,x 1)) :=
    (normalizedTheta_contDiff_two m hm p.1).comp (hpair 0 1)
  have hR : ContDiff ℝ 2 (fun x:MagCoord=>normalizedTheta n p.2 (x 2,x 3)) :=
    (normalizedTheta_contDiff_two n hn p.2).comp (hpair 2 3)
  have hEmbed : ContDiff ℝ 2 (spin0Embed : ℂ→Spin) := (spin0Embed.toContinuousLinearMap.restrictScalars ℝ).contDiff
  exact hEmbed.comp (hL.mul hR)

theorem positiveGroundCover_seam (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) :
    ∀ k x,positiveGroundCover m n hm hn p (x+e k)=phase m n k x • positiveGroundCover m n hm hn p x := by
  intro k x
  rw [positiveGroundCover_tensor,positiveGroundCover_tensor]
  unfold tensorRow
  rw [←map_smul]
  congr 1
  have hφ1 (a:ℝ) (b:UnitAddCircle) : φ m hm p.1 (a+1,b)=fourier (m:ℤ) b*φ m hm p.1 (a,b) :=
    (normalizedSection m hm p.1).2.2 a b
  have hφ2 (a:ℝ) (b:UnitAddCircle) : φ n hn p.2 (a+1,b)=fourier (n:ℤ) b*φ n hn p.2 (a,b) :=
    (normalizedSection n hn p.2).2.2 a b
  fin_cases k
  · simp [chart,e,phase,Pi.single_apply,hφ1,smul_eq_mul]
    ring
  · simp [chart,e,phase,Pi.single_apply,AddCircle.coe_add]
  · simp [chart,e,phase,Pi.single_apply,hφ2,smul_eq_mul]
    ring
  · simp [chart,e,phase,Pi.single_apply,AddCircle.coe_add]

/-- The sampled cover and the normalized joint Haar ground frame are
exactly the same field under quotient descent. -/
theorem positiveGroundCover_descend (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) (z:HaarRect) :
    descend (positiveGroundCover m n hm hn p) z=spin0Embed (tensorRow m n hm hn p z) := by
  unfold descend
  rw [positiveGroundCover_tensor,Classical.choose_spec (chart_surjective z)]

end
end XuGap.MagneticGroundCover947
#print axioms XuGap.MagneticGroundCover947.φ_lift_contDiff_two
#print axioms XuGap.MagneticGroundCover947.positiveGroundCover_contDiff_two
#print axioms XuGap.MagneticGroundCover947.positiveGroundCover_seam
#print axioms XuGap.MagneticGroundCover947.positiveGroundCover_descend

#print axioms XuGap.MagneticGroundCover947.normalizedTheta_contDiff_two
#print axioms XuGap.MagneticGroundCover947.normalizedTheta_eq
#print axioms XuGap.MagneticGroundCover947.positiveGroundCover_tensor
