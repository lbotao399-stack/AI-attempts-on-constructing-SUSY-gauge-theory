import XuGap.WardWilson
import XuGap.WardDensity
import XuGap.WardPolynomial
import XuGap.WardGaussianPath

/-!
# The derivative of the full weighted source, including zeros of the gauge weight
-/

noncomputable section
open Filter
open scoped Topology Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (β m : ℝ)
    (x : Bra (Slot n)) (U : Config n)

def amplitude (β m : ℝ) (x : Bra (Slot n)) (U : Config n) : ℂ :=
  gaugeFactor β U * fieldKet U m x

theorem along_amplitude : Along R.flow (amplitude β m x) U := by
  by_cases h : ‖slack (wilsonH U)‖ < 1
  · have hw : Along R.flow (fun V => fieldKet V m x) U :=
      (along_majorana R U h m).gaussian_read x
    exact (along_factor R β U).times hw
  · apply along_congr (along_const (0:ℂ))
    filter_upwards [supported_ball U h β] with V hv
    simp only [amplitude,gaugeFactor,hv,Complex.ofReal_zero,zero_mul]

def diracTangent (U : Config n) : Op n :=
  fun i j => velocity R.flow (fun V => overlap V i j) U

def massTangent (U : Config n) : Op n :=
  ((↑(1-m:ℝ)):ℂ) • diracTangent R U

theorem dirac_live (h : gaugeDensity β U ≠ 0) (i j : Slot n) :
    HasDerivAt (fun t => overlap (R.flow.move t U) i j) (diracTangent R U i j) 0 := by
  have hs := (link_slack h).trans_lt (by norm_num : (1023:ℝ) / 1024 < 1)
  exact ((along_dirac R U hs).entry i j).at_zero

theorem mass_live (h : gaugeDensity β U ≠ 0) (i j : Slot n) :
    HasDerivAt (fun t => massive (R.flow.move t U) m i j) (massTangent R m U i j) 0 := by
  simp only [massive,massTangent,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((dirac_live R β U h i j).const_mul _).const_add _

theorem majorana_live (h : gaugeDensity β U ≠ 0) (i j : Slot n) :
    HasDerivAt (fun t => majoranaMatrix (R.flow.move t U) m i j)
      ((charge * massTangent R m U : Op n) i j) 0 := by
  simp only [majoranaMatrix,Matrix.mul_apply]
  apply HasDerivAt.sum
  intro k _
  exact (mass_live R β m U h k j).const_mul _

def response (U : Config n) : ℂ :=
  velocity R.flow (gaugeFactor β) U * fieldKet U m x +
    gaugeFactor β U * differential (majoranaMatrix U m) (charge * massTangent R m U) x

theorem amplitude_live (h : gaugeDensity β U ≠ 0) :
    HasDerivAt (fun t => amplitude β m x (R.flow.move t U)) (response R β m x U) 0 := by
  have hh := sea_derivative (U := fun t => R.flow.move t U) (fun _ => m)
    (density_live R β U h) (majorana_live R β m U h) x
  have hw := (along_factor R β U).at_zero.mul hh
  simpa only [amplitude,response,R.flow.zero] using hw

theorem amplitude_zero (hz : gaugeDensity β U = 0) :
    HasDerivAt (fun t => amplitude β m x (R.flow.move t U)) 0 0 := by
  by_cases h : ‖slack (wilsonH U)‖ < 1
  · have hw : Along R.flow (fun V => fieldKet V m x) U :=
      (along_majorana R U h m).gaussian_read x
    have hd := (along_factor R β U).at_zero.mul hw.at_zero
    have he : gaugeFactor β U = 0 := by simp only [gaugeFactor,hz,Complex.ofReal_zero]
    simpa only [amplitude,R.flow.zero,he,factor_zero R β U hz,zero_mul,zero_add] using hd
  · have ht : Tendsto (fun t => R.flow.move t U) (𝓝 0) (𝓝 U) := by
      simpa only [ContinuousAt,R.flow.zero] using (R.flow.path U).continuousAt (x := 0)
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [ht.eventually (supported_ball U h β)] with t ht'
    simp only [amplitude,gaugeFactor,ht',Complex.ofReal_zero,zero_mul]

theorem amplitude_derivative :
    HasDerivAt (fun t => amplitude β m x (R.flow.move t U)) (response R β m x U) 0 := by
  by_cases h : gaugeDensity β U = 0
  · have he : gaugeFactor β U = 0 := by simp only [gaugeFactor,h,Complex.ofReal_zero]
    rw [response,factor_zero R β U h,he,zero_mul,zero_mul,zero_add]
    exact amplitude_zero R β m x U h
  · exact amplitude_live R β m x U h

#print axioms XuGap.Measured.amplitude
#print axioms XuGap.Measured.along_amplitude
#print axioms XuGap.Measured.diracTangent
#print axioms XuGap.Measured.massTangent
#print axioms XuGap.Measured.dirac_live
#print axioms XuGap.Measured.mass_live
#print axioms XuGap.Measured.majorana_live
#print axioms XuGap.Measured.response
#print axioms XuGap.Measured.amplitude_live
#print axioms XuGap.Measured.amplitude_zero
#print axioms XuGap.Measured.amplitude_derivative

end XuGap.Measured
