import XuGap.NativeMagneticNeutralLift947
import XuGap.MagneticNeutralPhysicalFloor947
namespace XuGap.NativeMagneticUnperturbedOpposite947
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
open XuGap.MagneticSpin947 XuGap.MagneticPhysicalProductFloor947 XuGap.MagneticNegativeProductFloor947
open XuGap.MagneticPhysicalScalarSlices947 XuGap.MagneticLandauFiniteFubini947 XuGap.MagneticLandauNormIdentity947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947 XuGap.MagneticCoverDescent947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticNegativeFlux947 XuGap.MagneticRealPlaneFloor947
open XuGap.MagneticNeutralPhysicalSlot947 XuGap.MagneticLandauFubini947 XuGap.MagneticNeutralPhysicalFloor947 XuGap.NativeMagneticNeutralLift947

/-- The physical opposite chirality in the chosen original gamma
frame is precisely slots 1 and 2; slots 0 and 3 are the charged
ground chirality for both magnetic signs. -/
def Opposite (f:MagCoord→Spin):Prop := ∀ x,f x 0=0 ∧ f x 3=0

theorem opposite_ground_positive (f:MagCoord→Spin) (h:Opposite f) (z:HaarRect):
    groundSpin 1 2 (by norm_num) (by norm_num) f z=0 := by
  have hz:scalar f 0=0:=by
    funext z
    exact (h _).1
  unfold groundSpin commonGround
  rw [hz]
  unfold leftGroundFinite rightGroundFinite groundLeft groundRight
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

theorem opposite_spinJ (f:MagCoord→Spin) (h:Opposite f):Opposite (spinJ ∘ f):=by
  intro x
  simp [Function.comp,spinJ,(h x).1,(h x).2]

theorem opposite_ground_negative (f:MagCoord→Spin) (h:Opposite f) (z:HaarRect):
    negGroundSpin 1 2 (by norm_num) (by norm_num) f z=0:=by
  unfold negGroundSpin
  rw [opposite_ground_positive _ (opposite_spinJ f h)]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ]

def physicalMass (f:MagCoord→Spin):ℝ :=
  ∫ z,‖descend f z‖^2 ∂(magMeasure.prod magMeasure)

def chargedEnergy (f:MagCoord→Spin):ℝ :=
  ∫ z,‖descend (D 1 2 0 1 f) z+descend (D 1 2 2 3 f) z‖^2 ∂(magMeasure.prod magMeasure)

def negativeEnergy (f:MagCoord→Spin):ℝ :=
  ∫ z,‖descend (negativeD 1 2 0 1 f) z+descend (negativeD 1 2 2 3 f) z‖^2 ∂(magMeasure.prod magMeasure)

theorem opposite_positive_floor (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f)
    (hs:∀ i x,f (x+e i)=phase 1 2 i x • f x) (ho:Opposite f):
    (4*Real.pi)*physicalMass f≤chargedEnergy f:=by
  have h:=physical_product_floor 1 2 (by norm_num) (by norm_num) f hf hs
  simp_rw [opposite_ground_positive f ho,sub_zero] at h
  have he:min (planeFloor 1) (planeFloor 2)=4*Real.pi:=by unfold planeFloor; norm_num; rw [min_eq_left (by linarith [Real.pi_pos])]; ring
  rw [he] at h
  exact h

theorem opposite_negative_floor (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f)
    (hs:∀ i x,f (x+e i)=negativePhase 1 2 i x • f x) (ho:Opposite f):
    (4*Real.pi)*physicalMass f≤negativeEnergy f:=by
  have h:=negative_product_floor 1 2 (by norm_num) (by norm_num) f hf hs
  simp_rw [opposite_ground_negative f ho,sub_zero] at h
  have he:min (planeFloor 1) (planeFloor 2)=4*Real.pi:=by unfold planeFloor; norm_num; rw [min_eq_left (by linarith [Real.pi_pos])]; ring
  rw [he] at h
  exact h

theorem opposite_neutral_mean (f:MagCoord→Spin) (ho:Opposite f):
    neutralConstant f=neutralMinusSpin (neutralMean f 1) (neutralMean f 2):=by
  have h0:scalar f 0=0:=funext (fun z=>(ho _).1)
  have h3:scalar f 3=0:=funext (fun z=>(ho _).2)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [neutralConstant,neutralMinusSpin,neutralMean,h0,h3, XuGap.NeutralProductMean947.productMean]

/-- Actual combined complement floor on the smooth opposite
sector of the reducible (1,2) magnetic reference. The neutral
mean is removed exactly; both charged rows need no subtraction.
Neutral colour σ3 can retain its factor-two squared trace. -/
theorem unperturbed_opposite_floor (fplus fminus f0:MagCoord→Spin)
    (hp:ContDiff ℝ 2 fplus) (hn:ContDiff ℝ 2 fminus) (h0:ContDiff ℝ 2 f0)
    (hsp:∀ i x,fplus (x+e i)=phase 1 2 i x • fplus x)
    (hsn:∀ i x,fminus (x+e i)=negativePhase 1 2 i x • fminus x)
    (hs0:∀ i x,f0 (x+e i)=f0 x)
    (hop:Opposite fplus) (hon:Opposite fminus) (ho0:Opposite f0):
    (4*Real.pi)*(physicalMass fplus+physicalMass fminus+
      2*(∫ z,‖descend f0 z-neutralMinusSpin (neutralMean f0 1) (neutralMean f0 2)‖^2 ∂(magMeasure.prod magMeasure)))≤
      chargedEnergy fplus+negativeEnergy fminus+
        2*(∫ z,‖descend (D 0 0 0 1 f0) z+descend (D 0 0 2 3 f0) z‖^2 ∂(magMeasure.prod magMeasure)):=by
  have h1:=opposite_positive_floor fplus hp hsp hop
  have h2:=opposite_negative_floor fminus hn hsn hon
  have h3:=neutral_physical_floor f0 h0 hs0
  rw [opposite_neutral_mean f0 ho0] at h3
  have hpi : 4*Real.pi≤(2*Real.pi)^2:=by nlinarith [Real.pi_gt_three]
  have hN:0≤(∫ z,‖descend f0 z-neutralMinusSpin (neutralMean f0 1) (neutralMean f0 2)‖^2∂(magMeasure.prod magMeasure)):=integral_nonneg (fun _=>sq_nonneg _)
  have h4:= (mul_le_mul_of_nonneg_right hpi hN).trans h3
  linarith only [h1,h2,h4]

end
end XuGap.NativeMagneticUnperturbedOpposite947
#print axioms XuGap.NativeMagneticUnperturbedOpposite947.opposite_ground_positive
#print axioms XuGap.NativeMagneticUnperturbedOpposite947.opposite_spinJ
#print axioms XuGap.NativeMagneticUnperturbedOpposite947.opposite_ground_negative
#print axioms XuGap.NativeMagneticUnperturbedOpposite947.opposite_positive_floor
#print axioms XuGap.NativeMagneticUnperturbedOpposite947.opposite_negative_floor
#print axioms XuGap.NativeMagneticUnperturbedOpposite947.opposite_neutral_mean
#print axioms XuGap.NativeMagneticUnperturbedOpposite947.unperturbed_opposite_floor
