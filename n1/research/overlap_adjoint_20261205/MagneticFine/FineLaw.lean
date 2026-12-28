import FineBilinear
import MeshGap

/-!
# Integration of the undivided magnetic Pfaffian and the two original centered sources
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
def pfDensity (b : Micro S) (U : Config b.side) : ℂ :=
  (twistedGauge b.β U:ℂ) * pfaffianOrdered (slotCount b.side)
    (orderedMatrix (charge * magneticOverlap U))

def sourceDensity (b : Micro S) (f g : Site b.side → ℝ) (U : Config b.side) : ℂ :=
  (twistedGauge b.β U:ℂ) * ((b.mass:ℂ)^2 *
    ∑ i : RootColor b.side, ∑ j : RootColor b.side, (f i.1:ℂ) * (g j.1:ℂ) *
      jointRead 0 (List.ofFn (massRows i j)) (magneticGaussian U) (gaussian (-charge)))

include p in
theorem pf_density (U : Config b.side) : pfDensity b U = (b.vac.density U : ℂ) := by
  change _ = (↑(twistedGauge b.β U * emptyRead U):ℂ)
  rw [pfDensity,Complex.ofReal_mul]
  by_cases h : twistedGauge b.β U = 0
  · simp [h]
  rw [←periodic_pfaffian p h,emptyRead]
  obtain ⟨_,r,hr⟩ := plus_choice b.side
  obtain ⟨_,s,hs⟩ := fine_choice U
  rw [hr,hs]
  exact congrArg (fun z : ℂ => (twistedGauge b.β U:ℂ)*z)
    (Complex.ext rfl (vacuum_sign r s).2.2)

include p in
theorem source_density (f g : Site b.side → ℝ) (U : Config b.side) :
    sourceDensity b f g U = (twistedGauge b.β U:ℂ) * barePair (plusKet b.side) (fineKet U) f g b.mass := by
  by_cases h : twistedGauge b.β U = 0
  · simp [sourceDensity,h]
  simp only [sourceDensity,barePair,four_coefficient p h]

include p in
theorem source_chiral (f g : MagCoord → ℝ) (U : Config b.side) :
    sourceDensity b (testAt b.side f) (testAt b.side g) U =
      originalDensity b (rawMass b f) (rawMass b g) U := by
  rw [source_density b p,←chiral_two]
  rfl

include p in
theorem source_marked (K : ℕ) (U : Config b.side) :
    sourceDensity b (gridProbe b.side 0 K) (gridProbe b.side Real.pi K) U =
      ((b.pair K).density U:ℂ) := by
  change _ = (↑(twistedGauge b.β U * doubleRead K b.mass U):ℂ)
  rw [source_density b p,Complex.ofReal_mul,doubleRead]
  obtain ⟨_,r,hr⟩ := plus_choice b.side
  obtain ⟨_,s,hs⟩ := fine_choice U
  rw [hr,hs]
  congr 1
  exact Complex.ext rfl (bare_positive r s (fun x => (profile_unit _).1)
    (fun x => (profile_unit _).1) b.mass).2

include p in
theorem pf_integrable :
    Integrable (pfDensity b) (linkMeasure b.side) ∧
      (∫ U, pfDensity b U ∂linkMeasure b.side) = (b.vac.integral:ℂ) := by
  rw [show pfDensity b = fun U => (b.vac.density U:ℂ) from funext (pf_density b p)]
  exact ⟨(density_integrable b.vac).ofReal,integral_complex_ofReal⟩

include p in
theorem source_integrable (f g : MagCoord → ℝ) :
    Integrable (sourceDensity b (testAt b.side f) (testAt b.side g)) (linkMeasure b.side) := by
  rw [show sourceDensity b (testAt b.side f) (testAt b.side g) =
    originalDensity b (rawMass b f) (rawMass b g) from funext (source_chiral b p f g)]
  exact original_integrable b _ _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pf_density
#print axioms XuGap.MagneticGrid.source_density
#print axioms XuGap.MagneticGrid.source_chiral
#print axioms XuGap.MagneticGrid.source_marked
#print axioms XuGap.MagneticGrid.pf_integrable
#print axioms XuGap.MagneticGrid.source_integrable
