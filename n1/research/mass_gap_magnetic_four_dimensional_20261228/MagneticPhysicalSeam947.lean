import XuGap.MagneticCrossSeam947
namespace XuGap.MagneticPhysicalSeam947
noncomputable section
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticDiracAnticommutator947 XuGap.MagneticCrossSeam947

/-- The actual two magnetic and two periodic transitions on the cover.
This is the original positive (m,n) adjoint charged sector. -/
def phase (m n:ℕ) (k:Fin 4) (x:MagCoord) : ℂ :=
  ![fourier (m:ℤ) (x 1:UnitAddCircle),1,
    fourier (n:ℤ) (x 3:UnitAddCircle),1] k

theorem phase_norm (m n:ℕ) (k:Fin 4) (x:MagCoord) :
    ‖phase m n k x‖=1 := by
  fin_cases k <;> simp [phase,fourier_norm]

theorem phase_cross_line (m n:ℕ) (j k:Fin 4) (h:crossPlane j k) (x:MagCoord) (t:ℝ) :
    phase m n k (x+t • e j)=phase m n k x := by
  fin_cases j <;> fin_cases k <;> simp [crossPlane] at h <;>
    simp [phase,e,Pi.single_apply]

theorem connection_cross_shift (m n:ℕ) (j k:Fin 4) (h:crossPlane j k) (x:MagCoord) :
    magneticC m n j (x+e k)=magneticC m n j x := by
  fin_cases j <;> fin_cases k <;> simp [crossPlane] at h <;>
    simp [magneticC,e,Pi.single_apply]

/-- Full physical seam preservation for either other-plane Dirac
operator. Exact for all positively charged fluxes, no assumption on
kernel or spectral convergence. -/
theorem physical_D_cross_seam (m n:ℕ) (f:MagCoord→Spin) (i j k:Fin 4)
    (hi:crossPlane i k) (hj:crossPlane j k)
    (hf:Differentiable ℝ f)
    (hs:∀ k x, f (x+e k)=phase m n k x • f x)
    (x:MagCoord) :
    D m n i j f (x+e k)=phase m n k x • D m n i j f x :=
  D_cross_seam m n f (phase m n k) i j k hf (hs k)
    (phase_cross_line m n i k hi) (phase_cross_line m n j k hj)
    (connection_cross_shift m n i k hi) (connection_cross_shift m n j k hj) x

end
end XuGap.MagneticPhysicalSeam947
#print axioms XuGap.MagneticPhysicalSeam947.phase_norm
#print axioms XuGap.MagneticPhysicalSeam947.phase_cross_line
#print axioms XuGap.MagneticPhysicalSeam947.connection_cross_shift
#print axioms XuGap.MagneticPhysicalSeam947.physical_D_cross_seam
