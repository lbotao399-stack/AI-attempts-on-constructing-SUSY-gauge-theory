import XuGap.MagneticPhysicalScalarSlices947
import XuGap.MagneticPhysicalEnergy947
namespace XuGap.MagneticSpinComponentEnergy947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticDiracSpinEnergy947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCoverDescent947 XuGap.MagneticDiracGreen947 XuGap.MagneticPhysicalSeam947
open XuGap.MagneticJointPlaneFloor947 XuGap.MagneticPhysicalScalarSlices947
open XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

def Lenergy (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) (z:HaarRect) : ℂ :=
  leftEnergy m s (physicalLeftData m n f k hf hs) z

def Renergy (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) (z:HaarRect) : ℂ :=
  leftEnergy n s (physicalRightData m n f k hf hs) z.swap

theorem Lenergy_continuous (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) :
    Continuous (Lenergy m n f hf hs k s) := leftEnergy_continuous m s _

theorem Renergy_continuous (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) :
    Continuous (Renergy m n f hf hs k s) := (leftEnergy_continuous n s _).comp continuous_swap

/-- Actual spin labels: 0,1 are annihilator for plane 12 and 2,3
adjoint. This is the original Clifford matrix action, not a spin
multiplicity assumption. -/
theorem physical_L_components (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (z:HaarRect) :
    ‖descend (D m n 0 1 f) z‖^2 =
      ‖Lenergy m n f hf hs 0 1 z‖^2+‖Lenergy m n f hf hs 1 1 z‖^2+
      ‖Lenergy m n f hf hs 2 (-1) z‖^2+‖Lenergy m n f hf hs 3 (-1) z‖^2 := by
  rw [descend_D_eq]
  change ‖g1 (descend (cov (magneticC m n) 0 f) z)+g2 (descend (cov (magneticC m n) 1 f) z)‖^2=_
  rw [plane12_spin_energy]
  unfold Lenergy
  simp_rw [physical_left_scalar_energy]
  norm_num

/-- Plane 34 has annihilator slots 0,2 and adjoint slots 1,3.
Only slot0 is a common lowest ground occupancy. -/
theorem physical_R_components (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (z:HaarRect) :
    ‖descend (D m n 2 3 f) z‖^2 =
      ‖Renergy m n f hf hs 0 1 z‖^2+‖Renergy m n f hf hs 1 (-1) z‖^2+
      ‖Renergy m n f hf hs 2 1 z‖^2+‖Renergy m n f hf hs 3 (-1) z‖^2 := by
  rw [descend_D_eq]
  change ‖g3 (descend (cov (magneticC m n) 2 f) z)+g4 (descend (cov (magneticC m n) 3 f) z)‖^2=_
  rw [plane34_spin_energy]
  unfold Renergy
  simp_rw [physical_right_scalar_energy]
  norm_num

def LE (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) : ℝ :=
  ∫ z,‖Lenergy m n f hf hs k s z‖^2 ∂(magMeasure.prod magMeasure)

def RE (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) : ℝ :=
  ∫ z,‖Renergy m n f hf hs k s z‖^2 ∂(magMeasure.prod magMeasure)

theorem LE_nonneg (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) :
    0≤LE m n f hf hs k s := integral_nonneg (fun _=>sq_nonneg _)

theorem RE_nonneg (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) (k:Fin 4) (s:ℝ) :
    0≤RE m n f hf hs k s := integral_nonneg (fun _=>sq_nonneg _)

/-- Exact four-component integral, elaborated as the same pointwise
sum so all finite physical energy terms remain present. -/
theorem integral_four_add (a b c d:HaarRect→ℝ)
    (ha:Integrable a (magMeasure.prod magMeasure)) (hb:Integrable b (magMeasure.prod magMeasure))
    (hc:Integrable c (magMeasure.prod magMeasure)) (hd:Integrable d (magMeasure.prod magMeasure)) :
    (∫ z,a z+b z+c z+d z ∂(magMeasure.prod magMeasure)) =
      (∫ z,a z ∂(magMeasure.prod magMeasure))+(∫ z,b z ∂(magMeasure.prod magMeasure))+
      (∫ z,c z ∂(magMeasure.prod magMeasure))+(∫ z,d z ∂(magMeasure.prod magMeasure)) := by
  have h1 : (∫ z,a z+b z ∂(magMeasure.prod magMeasure)) =
      (∫ z,a z ∂(magMeasure.prod magMeasure))+(∫ z,b z ∂(magMeasure.prod magMeasure)) := integral_add ha hb
  have h2 : (∫ z,a z+b z+c z ∂(magMeasure.prod magMeasure)) =
      (∫ z,a z+b z ∂(magMeasure.prod magMeasure))+(∫ z,c z ∂(magMeasure.prod magMeasure)) :=
    integral_add (ha.add hb) hc
  have h3 : (∫ z,a z+b z+c z+d z ∂(magMeasure.prod magMeasure)) =
      (∫ z,a z+b z+c z ∂(magMeasure.prod magMeasure))+(∫ z,d z ∂(magMeasure.prod magMeasure)) :=
    integral_add ((ha.add hb).add hc) hd
  rw [h3,h2,h1]

theorem L_integral_components (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) :
    (∫ z,‖descend (D m n 0 1 f) z‖^2 ∂(magMeasure.prod magMeasure)) =
      LE m n f hf hs 0 1+LE m n f hf hs 1 1+LE m n f hf hs 2 (-1)+LE m n f hf hs 3 (-1) := by
  have hi (k:Fin 4) (s:ℝ) : Integrable (fun z=>‖Lenergy m n f hf hs k s z‖^2) (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 2 _ (Lenergy_continuous m n f hf hs k s)).integrable_norm_pow (by norm_num)
  simp_rw [physical_L_components m n f hf hs]
  exact integral_four_add _ _ _ _ (hi 0 1) (hi 1 1) (hi 2 (-1)) (hi 3 (-1))

theorem R_integral_components (m n:ℕ) (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase m n i x • f x) :
    (∫ z,‖descend (D m n 2 3 f) z‖^2 ∂(magMeasure.prod magMeasure)) =
      RE m n f hf hs 0 1+RE m n f hf hs 1 (-1)+RE m n f hf hs 2 1+RE m n f hf hs 3 (-1) := by
  have hi (k:Fin 4) (s:ℝ) : Integrable (fun z=>‖Renergy m n f hf hs k s z‖^2) (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 2 _ (Renergy_continuous m n f hf hs k s)).integrable_norm_pow (by norm_num)
  simp_rw [physical_R_components m n f hf hs]
  exact integral_four_add _ _ _ _ (hi 0 1) (hi 1 (-1)) (hi 2 1) (hi 3 (-1))

end
end XuGap.MagneticSpinComponentEnergy947
#print axioms XuGap.MagneticSpinComponentEnergy947.Lenergy_continuous
#print axioms XuGap.MagneticSpinComponentEnergy947.Renergy_continuous
#print axioms XuGap.MagneticSpinComponentEnergy947.physical_L_components
#print axioms XuGap.MagneticSpinComponentEnergy947.physical_R_components
#print axioms XuGap.MagneticSpinComponentEnergy947.LE_nonneg
#print axioms XuGap.MagneticSpinComponentEnergy947.RE_nonneg
#print axioms XuGap.MagneticSpinComponentEnergy947.L_integral_components
#print axioms XuGap.MagneticSpinComponentEnergy947.R_integral_components

#print axioms XuGap.MagneticSpinComponentEnergy947.integral_four_add
