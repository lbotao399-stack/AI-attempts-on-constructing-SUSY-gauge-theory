import SelectedSector.FluxMassless
import BareChain

/-! Block the actual magnetic integrand at zero mass on the
trajectory lattice. The subtraction is the scalar of the same
disk, with no auxiliary finite-law identification. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {i k N : ℕ}

open ActualFiniteSU2OverlapU01 (Config linkMeasure)
open MagneticGrid

def fluxBlocked (S : Disk fam) (δ : ℝ) (i N : ℕ) {n : ℕ}
    (z : Chain ((fam.tr δ).size i N) n) (V : Config n) : ℝ :=
  Real.exp (-S.w δ i N) *
    z.out (fluxDensity ((fam.tr δ).lattice i N) ((fam.tr δ).β i N)) V

theorem flux_blocked_law (S : Disk fam) (δ : ℝ) (i N : ℕ) {n : ℕ}
    (z : Chain ((fam.tr δ).size i N) n) :
    Integrable (fluxBlocked S δ i N z) (linkMeasure n) ∧
    (∀ V, 0 ≤ fluxBlocked S δ i N z V) ∧
    (∫ V, fluxBlocked S δ i N z V ∂linkMeasure n) = Real.exp (-S.w δ i N) * ZP fam δ i N := by
  obtain ⟨c,k,p,b⟩ := flux_law ((fam.tr δ).lattice i N) ((fam.tr δ).β i N)
  obtain ⟨_,h,e⟩ := chain_integral z _ c.measurable k
  refine ⟨h.const_mul _,fun V => mul_nonneg (Real.exp_pos _).le (chain_positive z _ p V),?_⟩
  unfold fluxBlocked
  rw [integral_const_mul,e,b]
  rfl

#print axioms XuGap.SelectedSector.fluxBlocked
#print axioms XuGap.SelectedSector.flux_blocked_law
end XuGap.SelectedSector
