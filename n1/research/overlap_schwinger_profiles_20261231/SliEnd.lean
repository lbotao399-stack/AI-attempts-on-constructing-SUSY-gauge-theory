import SliFour
import PfBound

/-!
# A single lift for every scale and an arbitrarily small sector variance bound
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
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}
variable {w : Window} {m : ℕ} {r d : ℝ}


theorem upper_variance (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    {P : Fin m → Probe w} {g : Fin m → Test} (h : ∀ j, Lift κ (P j) (g j))
    (hr : 0 < r) (hd : w.hi < d) (W V : Label) {ε : ℝ}
    (e : (quartet G o P r d W V).re - ‖duo G o P r W V‖ ^ 2 < ε) :
    ∃ f, SectorMoments.UnitMass f ∧
      SectorMoments.varianceBound M.T (lifted g r) (M.read W) (M.read V) f < ε := by
  apply best_test b.fields b.relativity.spectrum hk
  rw [fixed_packets b.fields b.relativity.spectrum hk a h hr hd,gram_exact b hk a h hr]
  rw [quartet_norm b hk a hr hd] at e
  exact lt_of_le_of_lt (sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (proj_norm _) 2) le_rfl) e

theorem transfer : TransferClaim := by
  intro M S G o b m w P
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors M.T (PointProfiles.core b.fields b.relativity.spectrum) κ hk.1
  choose g h using fun j => lifts hk (P j)
  refine ⟨g,lifted g,fun _ hr j => at_scale hr (g j),fun _ hr j => zero_mass hk.1 (h j) hr,?_⟩
  intro r hr W V
  exact ⟨gram_exact b hk.1 a h hr W V,fun _ hd _ e => upper_variance b hk.1 a h hr hd W V e⟩

#print axioms SmoothProfiles.upper_variance
#print axioms SmoothProfiles.transfer
end SmoothProfiles
