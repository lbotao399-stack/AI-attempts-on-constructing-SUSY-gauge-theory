import ThermalWords.Occupied
import ThermalWords.Reweight
import ThermalWords.AllSources

/-! Exact matrix elements for the physical prepared ket, with the mass deformation and contact terms in their original order. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords XuGap.ActualU2SpinReality
open LatticeGap LatticeDag.Ordered LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {H : Op n} (a : H.IsHermitian)
variable {m u : ℝ} {r : ℂ}

def root (m : ℝ) : ℂ := (Real.sqrt (1-m) : ℂ)

theorem root_ne (hm : m < 1) : root m ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hm)).ne'

theorem root_sq (hm : m < 1) : (root m)^2 = 1 - (m:ℂ) := by
  rw [root,← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr hm.le)]
  simp

theorem active_exact (e : Hᵀ * J = J * H) (he : Even n) (u : ℝ) (hm : m < 1) (P : Obs n) :
    prepared (readObs (bitFermions occupation) false P) H u m =
      berezinOf (charge * withMass (soft (filling a u)) m)
        (order (rescale n (root m)⁻¹ P)) * (partition a u:ℂ) := by
  rw [prepared_loaded]
  have g := heat_ordered (bitFermions occupation) a (bit_filled _) (occupied n)
    (vacuum_corner occupation) e he hm (root_ne hm) (root_sq hm) u
    (rescale n (root m)⁻¹ P)
  rw [scale_drop _ (root_ne hm)] at g
  exact g

theorem full_massless (e : Hᵀ * J = J * H) (he : Even n) (u : ℝ) (P : Obs n) :
    prepared (readObs (bitFermions occupation) true P) H u 0 =
      berezinOf (charge * soft (filling a u)) P * (partition a u:ℂ) := by
  rw [prepared_loaded]
  have g := heat_all (bitFermions occupation) a (bit_filled _) (occupied n)
    (vacuum_corner occupation) e he (show (0:ℝ) < 1 by norm_num) (one_ne_zero (α:=ℂ))
    (by norm_num) u P
  have t : mixed (bitFermions (occupation (n:=n))) 1 = col (bitFermions occupation) true :=
    funext fun i => by simp [mixed,surplus]
  rw [t] at g
  simpa only [withMass,Complex.ofReal_zero,sub_zero,Complex.ofReal_one,one_smul,
    zero_smul,zero_add] using g

#print axioms ThermalWords.root
#print axioms ThermalWords.root_ne
#print axioms ThermalWords.root_sq
#print axioms ThermalWords.active_exact
#print axioms ThermalWords.full_massless

end ThermalWords
end
