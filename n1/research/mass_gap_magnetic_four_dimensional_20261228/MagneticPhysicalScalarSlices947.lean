import XuGap.MagneticJointPlaneFloor947
import XuGap.MagneticDiracGreen947
namespace XuGap.MagneticPhysicalScalarSlices947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCoverDescent947 XuGap.MagneticCoverCov947 XuGap.MagneticPhysicalSeam947
open XuGap.MagneticSliceDerivatives947 XuGap.MagneticCoverGreen947 XuGap.MagneticDiracGreen947
open XuGap.MagneticJointPlaneFloor947 XuGap.MagneticMeasureBounds947
open XuGap.MagneticTwoPlaneGap947 XuGap.MagneticCovariantFourier947
abbrev Rect := ℝ×UnitAddCircle

def scalar (f:MagCoord→Spin) (k:Fin 4) (z:HaarRect) : ℂ := descend f z k

def scalarPartial (f:MagCoord→Spin) (i k:Fin 4) (z:HaarRect) : ℂ := descend (pD i f) z k

def slotLinear (k:Fin 4) : Spin→L[ℝ]ℂ :=
  (PiLp.proj (𝕜:=ℂ) 2 (fun _:Fin 4=>ℂ) k).restrictScalars ℝ

theorem scalar_continuous (f:MagCoord→Spin) (k:Fin 4) (hf:Continuous f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    Continuous (scalar f k) :=
  (slotLinear k).continuous.comp (descend_continuous f hf h1 h3)

theorem scalarPartial_continuous (f:MagCoord→Spin) (i k:Fin 4) (hf:ContDiff ℝ 1 f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    Continuous (scalarPartial f i k) :=
  scalar_continuous (pD i f) k
    ((hf.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const))
    (partial_periodic_y i 1 f (hf.differentiable (by norm_num)) h1)
    (partial_periodic_y i 3 f (hf.differentiable (by norm_num)) h3)

/-- Actual first-plane spin component data from C¹ cover and original
four unitary transition laws. No extra smooth slice assumption. -/
def physicalLeftData (m n:ℕ) (f:MagCoord→Spin) (k:Fin 4)
    (hf:ContDiff ℝ 1 f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) : LeftData m where
  u := scalar f k
  ux := scalarPartial f 0 k
  uy := scalarPartial f 1 k
  hu := scalar_continuous f k hf.continuous
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)
  hux := scalarPartial_continuous f 0 k hf
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)
  huy := scalarPartial_continuous f 1 k hf
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)
  seam x y z := by
    unfold scalar
    rw [desc_first_x_seam m n f (fun x=>by simpa [phase] using hs 1 x)
      (fun x=>by simpa [phase] using hs 3 x) (hs 0)]
    rfl
  xDeriv x y z := by
    have h := desc_first_x_deriv f (hf.differentiable (by norm_num))
      (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x) x y z
    exact (slotLinear k).hasFDerivAt.comp_hasDerivAt x h
  yDeriv x y z := by
    have h := desc_first_y_deriv f (hf.differentiable (by norm_num))
      (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x) x y z
    exact (slotLinear k).hasFDerivAt.comp_hasDerivAt y h

/-- Actual second-plane spin component with spectator order reversed.
The measure is still the same original physical product. -/
def physicalRightData (m n:ℕ) (f:MagCoord→Spin) (k:Fin 4)
    (hf:ContDiff ℝ 1 f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) : LeftData n where
  u z := scalar f k z.swap
  ux z := scalarPartial f 2 k z.swap
  uy z := scalarPartial f 3 k z.swap
  hu := (scalar_continuous f k hf.continuous
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)).comp continuous_swap
  hux := (scalarPartial_continuous f 2 k hf
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)).comp continuous_swap
  huy := (scalarPartial_continuous f 3 k hf
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)).comp continuous_swap
  seam x y z := by
    unfold scalar
    change descend f (z,(x+1,y)) k=_
    rw [desc_second_x_seam m n f (fun x=>by simpa [phase] using hs 1 x)
      (fun x=>by simpa [phase] using hs 3 x) (hs 2)]
    rfl
  xDeriv x y z := by
    have h := desc_second_x_deriv f (hf.differentiable (by norm_num))
      (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x) x y z
    exact (slotLinear k).hasFDerivAt.comp_hasDerivAt x h
  yDeriv x y z := by
    have h := desc_second_y_deriv f (hf.differentiable (by norm_num))
      (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x) x y z
    exact (slotLinear k).hasFDerivAt.comp_hasDerivAt y h

theorem physical_scalar_bound (m n:ℕ) (f:MagCoord→Spin) (k:Fin 4)
    (hf:Continuous f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) :
    ∃ C:ℝ,0≤C ∧ ∀ z,‖scalar f k z‖≤C := by
  have h1 : ∀ x,f (x+e 1)=f x := by intro x; simpa [phase] using hs 1 x
  have h3 : ∀ x,f (x+e 3)=f x := by intro x; simpa [phase] using hs 3 x
  apply product_periodic_norm_bound _ (scalar_continuous f k hf h1 h3)
  · intro x y z
    unfold scalar
    rw [desc_first_x_seam m n f h1 h3 (hs 0)]
    change ‖fourier (m:ℤ) y*descend f ((x,y),z) k‖=_
    simp [norm_mul,fourier_norm]
  · intro x y z
    unfold scalar
    rw [desc_second_x_seam m n f h1 h3 (hs 2)]
    change ‖fourier (n:ℤ) y*descend f (z,(x,y)) k‖=_
    simp [norm_mul,fourier_norm]

theorem physical_left_scalar_energy (m n:ℕ) (f:MagCoord→Spin) (k:Fin 4)
    (hf:ContDiff ℝ 1 f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) (s:ℝ) (z:HaarRect) :
    leftEnergy m s (physicalLeftData m n f k hf hs) z =
      (s:ℂ)*descend (cov (magneticC m n) 0 f) z k+
      Complex.I*descend (cov (magneticC m n) 1 f) z k := by
  have h1 : ∀ x,f (x+e 1)=f x := by intro x; simpa [phase] using hs 1 x
  have h3 : ∀ x,f (x+e 3)=f x := by intro x; simpa [phase] using hs 3 x
  unfold leftEnergy physicalLeftData firstOrder covY scalar scalarPartial
  rw [cov_descend_eq m n 0 f (hf.differentiable (by norm_num)) h1 h3,
    cov_descend_eq m n 1 f (hf.differentiable (by norm_num)) h1 h3]
  change _ = (s:ℂ)*(descend (pD 0 f) z k+0*descend f z k)+
    Complex.I*(descend (pD 1 f) z k + (-(2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(z.1.1:ℂ)))*descend f z k)
  ring_nf

theorem physical_right_scalar_energy (m n:ℕ) (f:MagCoord→Spin) (k:Fin 4)
    (hf:ContDiff ℝ 1 f) (hs:∀ i x,f (x+e i)=phase m n i x • f x) (s:ℝ) (z:HaarRect) :
    leftEnergy n s (physicalRightData m n f k hf hs) z.swap =
      (s:ℂ)*descend (cov (magneticC m n) 2 f) z k+
      Complex.I*descend (cov (magneticC m n) 3 f) z k := by
  have h1 : ∀ x,f (x+e 1)=f x := by intro x; simpa [phase] using hs 1 x
  have h3 : ∀ x,f (x+e 3)=f x := by intro x; simpa [phase] using hs 3 x
  unfold leftEnergy physicalRightData firstOrder covY scalar scalarPartial
  rw [cov_descend_eq m n 2 f (hf.differentiable (by norm_num)) h1 h3,
    cov_descend_eq m n 3 f (hf.differentiable (by norm_num)) h1 h3]
  change (s:ℂ)*descend (pD 2 f) z k+Complex.I*(descend (pD 3 f) z k-2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(z.2.1:ℂ)*descend f z k)=_
  change _ = (s:ℂ)*(descend (pD 2 f) z k+0*descend f z k)+
    Complex.I*(descend (pD 3 f) z k + (-(2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(z.2.1:ℂ)))*descend f z k)
  ring_nf

end
end XuGap.MagneticPhysicalScalarSlices947
#print axioms XuGap.MagneticPhysicalScalarSlices947.scalar_continuous
#print axioms XuGap.MagneticPhysicalScalarSlices947.scalarPartial_continuous
#print axioms XuGap.MagneticPhysicalScalarSlices947.physical_scalar_bound
#print axioms XuGap.MagneticPhysicalScalarSlices947.physical_left_scalar_energy
#print axioms XuGap.MagneticPhysicalScalarSlices947.physical_right_scalar_energy
