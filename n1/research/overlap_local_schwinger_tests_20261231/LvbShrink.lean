import LvbClaim
import LvtEnd
import LatticeDag.Split.Fields.ABound

/-!
# Rescale without moving support or changing the zero-integral condition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}
open PointProfiles Recon
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}
variable {d : ℕ}

open LatticeDag.BoundsSplit LatticeDag.Split

theorem shrink (d : ℕ) (f : Probe w) (b : tsupport f.f ⊆ O) :
    ∃ (u : Probe w) (c : ℂ), c ≠ 0 ∧ u.f = c • f.f ∧ Admissible O d u := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  let t := (norms d).sup (schwartzSeminormFamily ℂ E4 ℂ) f.f + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos
    (apply_nonneg ((norms d).sup (schwartzSeminormFamily ℂ E4 ℂ)) f.f) zero_lt_one
  let c := (t : ℂ)⁻¹
  have s := tsupport_smul_sub c f.f
  have m : (∫ x, (c • f.f : Test) x) = 0 := by
    have e := map_smul (SchwartzMap.integralCLM ℂ (volume : Measure E4) (V := ℂ)) c f.f
    exact e.trans (by rw [SchwartzMap.integralCLM_apply,f.mass,smul_zero])
  let u : Probe w := ⟨c • f.f,f.compact.of_isClosed_subset (isClosed_tsupport _) s,
    m,fun x hx => f.times x (s hx)⟩
  refine ⟨u,c,inv_ne_zero (by exact_mod_cast ht.ne'),rfl,s.trans b,fun j hj => ?_⟩
  change SchwartzMap.seminorm ℂ 0 j ((t : ℂ)⁻¹ • f.f) ≤ 1
  rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le,inv_mul_le_one₀ ht]
  exact (le_norms hj _).trans (le_of_lt (lt_add_one _))

#print axioms LocalVacuumTests.shrink
end LocalVacuumTests
