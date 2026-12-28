import ChartProbe

/-!
# Recombining the physical four-volumes of the two insertions
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}

variable (a : Cover ρ)

def profileMass (S : MagneticScales) (f : MagCoord → ℝ) :=
  S.period^4 * ∫ y in Set.Icc (0:MagCoord) 1, f y

theorem local_mass (K : ℕ) (t : ℝ) (S : MagneticScales) :
    ∑ x ∈ a.centers, profileMass S (a.localProbe K t x) = S.period^4 * total K t := by
  unfold profileMass total
  rw [←mul_sum]
  have h (x : MagCoord) (_ : x ∈ a.centers) :
      IntegrableOn (a.localProbe K t x) (Set.Icc (0:MagCoord) 1) :=
    (local_smooth a K t x).continuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [←integral_finset_sum a.centers h]
  simp_rw [local_sum]

theorem local_pair_mass (K : ℕ) (S : MagneticScales) :
    ∑ x ∈ a.centers, ∑ y ∈ a.centers, profileMass S (a.localProbe K 0 x) *
      profileMass S (a.localProbe K π y) = profiles S K := by
  simp only [←mul_sum,←sum_mul,local_mass,profiles]
  ring

theorem local_complex_mass (K : ℕ) (S : MagneticScales) (u : ℂ) :
    ∑ x ∈ a.centers, ∑ y ∈ a.centers, u * (↑(profileMass S (a.localProbe K 0 x) *
      profileMass S (a.localProbe K π y)) : ℂ) = u * ↑(profiles S K) := by
  rw [←local_pair_mass a K S]
  simp only [Complex.ofReal_sum,mul_sum]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.local_mass
#print axioms XuGap.MagneticGrid.local_pair_mass
#print axioms XuGap.MagneticGrid.local_complex_mass
