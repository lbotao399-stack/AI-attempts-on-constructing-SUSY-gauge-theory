import FineLaw

/-!
# Normalization after integration, and disjoint support of the two ordered densities
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge spinJ orderedMatrix orderedWord pfaffianOrdered slotCount)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
variable {n : ℕ} {β : ℝ} {A : Config n}
open XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
variable {P : Op n} {V : Ket (Slot n)} {m : ℕ}
variable {l b r : List (Fields n)} {u : Fields n}
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
variable (b : Micro S) (p : Even b.side)
include p in
theorem magnetic_zeros (K : ℕ) (U : Config b.side) :
    pfDensity b U * sourceDensity b (gridProbe b.side 0 K) (gridProbe b.side Real.pi K) U = 0 := by
  rw [pf_density b p,source_marked b p,←Complex.ofReal_mul,density_disjoint,Complex.ofReal_zero]

include p in
theorem source_integral (K : ℕ) :
    Integrable (sourceDensity b (gridProbe b.side 0 K) (gridProbe b.side Real.pi K))
      (linkMeasure b.side) ∧
    (∫ U, sourceDensity b (gridProbe b.side 0 K) (gridProbe b.side Real.pi K) U
      ∂linkMeasure b.side) = ((b.pair K).integral:ℂ) := by
  rw [show sourceDensity b (gridProbe b.side 0 K) (gridProbe b.side Real.pi K) =
    fun U => ((b.pair K).density U:ℂ) from funext (source_marked b p K)]
  exact ⟨(density_integrable (b.pair K)).ofReal,integral_complex_ofReal⟩

def normalizedMass (b : Micro S) (f g : MagCoord → ℝ) :=
  (∫ U, sourceDensity b (testAt b.side f) (testAt b.side g) U ∂linkMeasure b.side) /
    (∫ U, pfDensity b U ∂linkMeasure b.side)

include p in
theorem normalized_mass (f g : MagCoord → ℝ) :
    normalizedMass b f g = rawRead b (rawMass b f) (rawMass b g) := by
  rw [normalizedMass,raw_integral,(pf_integrable b p).2]
  simp_rw [source_chiral b p]

include p in
theorem normalized_probes (K : ℕ) :
    normalizedMass b (unitProbe K 0) (unitProbe K Real.pi) = (b.quotient K:ℂ) := by
  have a (t : ℝ) : gridProbe b.side t K = testAt b.side (unitProbe K t) :=
    funext fun x => at_site x t K
  rw [normalizedMass,←a,←a,(source_integral b p K).2,(pf_integrable b p).2,←Complex.ofReal_div]
  rfl

include p in
theorem normalized_transport (f g : MagCoord → ℝ) (z : Chain b.side S.n) :
    normalizedMass b f g =
      (∫ V, heldDensity b z (rawMass b f) (rawMass b g) V ∂linkMeasure S.n) /
        (b.vac.compensated:ℂ) := by
  rw [normalized_mass b p,transported_reading _ z]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.magnetic_zeros
#print axioms XuGap.MagneticGrid.source_integral
#print axioms XuGap.MagneticGrid.normalized_mass
#print axioms XuGap.MagneticGrid.normalized_probes
#print axioms XuGap.MagneticGrid.normalized_transport
