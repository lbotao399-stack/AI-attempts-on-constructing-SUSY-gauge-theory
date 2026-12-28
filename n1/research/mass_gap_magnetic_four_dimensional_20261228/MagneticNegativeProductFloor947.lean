import XuGap.MagneticPhysicalProductFloor947
import XuGap.MagneticNegativeFlux947
namespace XuGap.MagneticNegativeProductFloor947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticDiracAnticommutator947 XuGap.MagneticNegativeFlux947
open XuGap.MagneticCoverDescent947 XuGap.MagneticPhysicalProductFloor947
open XuGap.MagneticRealPlaneFloor947 XuGap.MagneticLandauNormIdentity947

theorem spinJ_neg (v:Spin) : spinJ (-v) = -spinJ v := by
  simpa only [neg_one_smul,star_neg,star_one] using spinJ_smul (-1:ℂ) v

theorem spinJ_sub (v w:Spin) : spinJ (v-w)=spinJ v-spinJ w := by
  rw [sub_eq_add_neg,spinJ_add,spinJ_neg,sub_eq_add_neg]

def negGroundSpin (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin) (z:HaarRect) : Spin :=
  -spinJ (groundSpin m n hm hn (spinJ ∘ f) z)

theorem negative_ground_slot (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin) (z:HaarRect) :
    negGroundSpin m n hm hn f z = !₂[0,0,0,star (commonGround m n hm hn (spinJ ∘ f) z)] := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [negGroundSpin,groundSpin,spinJ]

/-- Actual negative-flux reference floor obtained by the original
Majorana real-linear isometry. Both flux signs are reversed and the
same physical Dirac operator is intertwined, not an occupancy swap
within the positive bundle. -/
theorem negative_product_floor (m n:ℕ) (hm:0 < m) (hn:0 < n) (f:MagCoord→Spin)
    (hf:ContDiff ℝ 2 f) (hs:∀ k x,f (x+e k)=negativePhase m n k x • f x) :
    min (planeFloor m) (planeFloor n) *
      (∫ z,‖descend f z-negGroundSpin m n hm hn f z‖^2 ∂(magMeasure.prod magMeasure)) ≤
      ∫ z,‖descend (negativeD m n 0 1 f) z+descend (negativeD m n 2 3 f) z‖^2 ∂(magMeasure.prod magMeasure) := by
  let F := spinJ ∘ f
  have hF : ContDiff ℝ 2 F := (spinJ_contDiff 2).comp hf
  have hsF := spinJ_negative_seam m n f hs
  have h := physical_product_floor m n hm hn F hF hsF
  have hnorm (z:HaarRect) : ‖descend f z-negGroundSpin m n hm hn f z‖ =
      ‖descend F z-groundSpin m n hm hn F z‖ := by
    rw [←spinJ_norm (descend f z-negGroundSpin m n hm hn f z),spinJ_sub]
    unfold negGroundSpin
    rw [spinJ_neg,spinJ_sq,neg_neg]
    rfl
  have hD (i j:Fin 4) (z:HaarRect) :
      descend (D m n i j F) z=spinJ (descend (negativeD m n i j f) z) := by
    unfold descend F
    exact spinJ_negative_D m n i j f _ ((hf.differentiable (by norm_num)) _)
  have henergy (z:HaarRect) :
      ‖descend (D m n 0 1 F) z+descend (D m n 2 3 F) z‖ =
        ‖descend (negativeD m n 0 1 f) z+descend (negativeD m n 2 3 f) z‖ := by
    rw [hD,hD,←spinJ_add,spinJ_norm]
  simp_rw [←hnorm,henergy] at h
  exact h

end
end XuGap.MagneticNegativeProductFloor947
#print axioms XuGap.MagneticNegativeProductFloor947.spinJ_neg
#print axioms XuGap.MagneticNegativeProductFloor947.spinJ_sub
#print axioms XuGap.MagneticNegativeProductFloor947.negative_ground_slot
#print axioms XuGap.MagneticNegativeProductFloor947.negative_product_floor
