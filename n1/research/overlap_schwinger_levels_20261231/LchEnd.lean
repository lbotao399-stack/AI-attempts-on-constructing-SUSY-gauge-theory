import LchMixture

/-!
# The excess above the two-point square has the sector variance as its infimum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}
open Recon
variable {M : Mixture} {κ : ℝ → Test} {s : ℝ}

theorem mixture : MixtureClaim := by
  intro S G o M pt b m w P
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors M.T (PointProfiles.core b.fields b.relativity.spectrum) κ hk.1
  choose g h using fun j => lifts hk (P j)
  refine ⟨g,lifted g,fun _ hr j => PointProfiles.at_scale hr (g j),
    fun _ hr j => zero_mass hk.1 (h j) hr,?_⟩
  intro r hr W V
  refine ⟨(gram_exact b hk.1 a h hr W V).trans (two_reading pt hr P W V).symm,?_⟩
  intro D c
  have t := excess_limit pt b hk.1 a h hr W V c
  refine ⟨t,?_,?_⟩
  · rintro _ ⟨d,hd,rfl⟩
    rw [centered_eq pt b hk.1 a h hr hd _ _ c,Excess,four_norm pt b hk.1 a hr hd]
    exact sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (proj_norm _) 2) le_rfl
  intro x hx
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_gt_atTop w.hi] with d hd
  exact hx ⟨d,hd,rfl⟩

#print axioms LevelReadings.mixture
end LevelReadings
