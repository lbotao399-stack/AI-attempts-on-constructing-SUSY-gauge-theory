import XuGap.ActualNativeGlobalOperator
import XuGap.ActualNativeActualContour
namespace XuGap.ActualNativeBandHaar
noncomputable section
open Complex MeasureTheory UnitAddTorus
open scoped InnerProductSpace BigOperators
open XuGap.MagneticSpin947 XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator XuGap.ActualNativeGlobalCenter
open XuGap.ActualNativeActualContour XuGap.ActualNativeTorusLift
open XuGap.NativeActualSmoothBand947

def basisSpin (i:Fin 4):Spin:=EuclideanSpace.single i (1:ℂ)

def bandEntry (k:ℕ) (i j:Fin 4) (p:CArgs):ℂ:=
  (globalApply k p (basisSpin j)) i

theorem bandEntry_differentiable (k:ℕ) (i j:Fin 4) (p:CArgs)
    (hi:∀ l,|(p l).im|<globalWidth):
    DifferentiableAt ℂ (bandEntry k i j) p:=by
  exact ((EuclideanSpace.proj i:Spin→L[ℂ]ℂ).differentiableAt).comp p
    (globalApply_joint_diff k p (basisSpin j) hi)

theorem bandEntry_periodic (k:ℕ) (i j:Fin 4) (p:CArgs) (m:Fin 4→ℤ):
    bandEntry k i j (fun l=>p l+(m l:ℂ)*(2*(Real.pi:ℂ)))=bandEntry k i j p:=by
  unfold bandEntry
  rw [globalApply_periodic]

theorem bandEntry_bound (k:ℕ) (i j:Fin 4) (p:CArgs)
    (hi:∀ l,|(p l).im|≤globalWidth):
    ‖bandEntry k i j p‖≤globalBound:=by
  have h:‖basisSpin j‖=1:=by simp [basisSpin,EuclideanSpace.norm_single]
  have hb:=globalApply_bound k p (basisSpin j) hi
  rw [h,mul_one] at hb
  have hI:⟪basisSpin i,globalApply k p (basisSpin j)⟫_ℂ=bandEntry k i j p:=by
    simp [basisSpin,bandEntry,EuclideanSpace.inner_single_left]
  rw [←hI]
  exact (norm_inner_le_norm _ _).trans (by simp [basisSpin,EuclideanSpace.norm_single];exact hb)

def haarEntry (k:ℕ) (i j:Fin 4):C(ActualNativeTorusLift.Torus,ℂ):=
  liftTorusContinuous (fun x=>bandEntry k i j (complexPoint x 0))
    (continuous_iff_continuousAt.mpr (fun x=>
      (bandEntry_differentiable k i j _ (by intro l;rw [complexPoint_im];simp [globalWidth_pos])).continuousAt.comp
        (complexPoint_continuous 0).continuousAt))
    (fun x m=>by
      change bandEntry k i j (complexPoint (fun l=>x l+(m l:ℝ)) 0)=bandEntry k i j (complexPoint x 0)
      have h:complexPoint (fun l=>x l+(m l:ℝ)) 0=
        fun l=>complexPoint x 0 l+(m l:ℂ)*(2*(Real.pi:ℂ)):=by
        funext l;unfold complexPoint;push_cast;ring
      rw [h,bandEntry_periodic])

theorem haarEntry_real (k:ℕ) (i j:Fin 4) (p:Fin 4→ℝ) (hp:∀ l,|p l|≤Real.pi):
    haarEntry k i j (ActualNativeTorusLift.circleMap (fun l=>p l/(2*Real.pi)))=
      (smoothBandOperator k p (basisSpin j)) i:=by
  unfold haarEntry
  change liftTorus (fun x=>bandEntry k i j (complexPoint x 0))
      (ActualNativeTorusLift.circleMap (fun l=>p l/(2*Real.pi)))=_
  rw [liftTorus_apply]
  · unfold bandEntry
    have he:complexPoint (fun l=>p l/(2*Real.pi)) 0=fun l=>(p l:ℂ):=by
      funext l
      unfold complexPoint
      simp
      field_simp [Real.pi_ne_zero]
    rw [he,globalApply_real k p (basisSpin j) hp]
  · intro x m
    change bandEntry k i j (complexPoint (fun l=>x l+(m l:ℝ)) 0)=bandEntry k i j (complexPoint x 0)
    have h:complexPoint (fun l=>x l+(m l:ℝ)) 0=
      fun l=>complexPoint x 0 l+(m l:ℂ)*(2*(Real.pi:ℂ)):=by
      funext l;unfold complexPoint;push_cast;ring
    rw [h,bandEntry_periodic]

/-- True Haar coefficient of the original integer-width smooth band,
with one common strictly positive strip width independent of width. -/
theorem haarEntry_decay (k:ℕ) (i j:Fin 4) (n:Fin 4→ℤ):
    ‖mFourierCoeff (haarEntry k i j) n‖≤
      globalBound*Real.exp (-(globalWidth/2)*∑ l:Fin 4,|(n l:ℝ)|):=by
  have h:=strip_Haar_actual_bound (bandEntry k i j) globalWidth globalBound (globalWidth/2)
    globalWidth_pos (half_pos globalWidth_pos) (by linarith [globalWidth_pos])
    (bandEntry_differentiable k i j) (bandEntry_periodic k i j)
    (fun p hp=>bandEntry_bound k i j p (fun l=>(hp l).trans (by linarith [globalWidth_pos]))) n
  exact h

#print axioms XuGap.ActualNativeBandHaar.bandEntry_differentiable
#print axioms XuGap.ActualNativeBandHaar.bandEntry_periodic
#print axioms XuGap.ActualNativeBandHaar.bandEntry_bound
#print axioms XuGap.ActualNativeBandHaar.haarEntry_real
#print axioms XuGap.ActualNativeBandHaar.haarEntry_decay
end
end XuGap.ActualNativeBandHaar
