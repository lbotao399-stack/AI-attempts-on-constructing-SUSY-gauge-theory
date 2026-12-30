import ThermalWords.ChargeTranspose
import ThermalWords.EveryPolynomial
import ThermalWords.ScalarIdentity

/-! Exact heat identity in the abstract CAR algebra. No division by the top minor of the Gaussian source matrix. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {V K : A} {u : ℝ} {R : Op n}
variable (a : H.IsHermitian)
open LatticeGap LatticeDag.Ordered LatticeDag.Exchange
variable {m : ℝ} {r : ℂ}

theorem normalization (h : Filled F occupation) (v : BaseState F V) (hv : F.vacuum V = 1)
    (e : Hᵀ * J = J * H) (he : Even n) (hm : m < 1) (hr : r ≠ 0)
    (h2 : r^2 = 1 - (m:ℂ)) (u : ℝ) :
    F.vacuum (top (mixed F r) * loaded F V H u m) = (partition a u:ℂ) := by
  rw [loaded,top_mass F h hm hr h2]
  exact leading_value F a h v hv e he u

theorem heat_all (h : Filled F occupation) (v : BaseState F V) (hv : F.vacuum V = 1)
    (e : Hᵀ * J = J * H) (he : Even n) (hm : m < 1) (hr : r ≠ 0)
    (h2 : r^2 = 1 - (m:ℂ)) (u : ℝ) (P : Obs n) :
    F.vacuum (polynomial (mixed F r) P * loaded F V H u m) =
      berezinOf (charge * withMass (soft (filling a u)) m) P * (partition a u:ℂ) := by
  rw [all_polynomials F h hr (loaded_equation F h hr h2 e v (filling_solves a u))
    (soft_skew a e u m),normalization F a h v hv e he hm hr h2]

theorem heat_ordered (h : Filled F occupation) (v : BaseState F V) (hv : F.vacuum V = 1)
    (e : Hᵀ * J = J * H) (he : Even n) (hm : m < 1) (hr : r ≠ 0)
    (h2 : r^2 = 1 - (m:ℂ)) (u : ℝ) (P : Obs n) :
    F.vacuum (polynomial (r • col F false) P * loaded F V H u m) =
      berezinOf (charge * withMass (soft (filling a u)) m) (order P) * (partition a u:ℂ) := by
  rw [← contacts F h hr,heat_all F a h v hv e he hm hr h2]

#print axioms ThermalWords.normalization
#print axioms ThermalWords.heat_all
#print axioms ThermalWords.heat_ordered

end ThermalWords
end
