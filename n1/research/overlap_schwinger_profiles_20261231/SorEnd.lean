import SorProduct

/-!
# Identify the raw readings with native Schwinger functions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {r d : ℝ} {w : Window} {m : ℕ}

variable {S : Schwinger} {G : Points} {o : Ops}

theorem two_reading (b : PointClauses S G o) (hr : 0 < r)
    (P : Fin m → Probe w) (W V : Label) :
    twoTest S o P r W V = duo G o P r W V := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  unfold twoTest duo
  refine Finset.sum_congr rfl fun j _ => ?_
  have k := ordered_two hr (P j)
  rw [b.kernel _ _ _ k,scaled_two hr (kernel_integrable b _ k)]
  simp only [← integral_const_mul,two_product hr]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  ac_rfl

theorem four_reading (b : PointClauses S G o) (hr : 0 < r) (hd : w.hi < d)
    (P : Fin m → Probe w) (W V : Label) :
    fourTest S o P r d W V = quartet G o P r d W V := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  unfold fourTest quartet
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have t := ordered_four hr hd (P j) (P k)
  rw [b.kernel _ _ _ t,scaled_four hr d (kernel_integrable b _ t)]
  simp only [← integral_const_mul,four_product hr]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with v
  ac_rfl

theorem readings : ReadingClaim := by
  intro S G o b m w P r d hr hd W V
  exact ⟨two_reading b hr P W V,four_reading b hr hd P W V⟩

#print axioms SmoothProfiles.two_reading
#print axioms SmoothProfiles.four_reading
#print axioms SmoothProfiles.readings
end SmoothProfiles
