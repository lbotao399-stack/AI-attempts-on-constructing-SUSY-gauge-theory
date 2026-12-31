import MlyBuild

/-!
# Every allowed decomposition passes the projected coordinate tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open LevelReadings
open SectorMoments (Width labels)
variable {n m k j : ℕ} {r : ℕ → ℝ} {f g : ℕ → ℂ} {δ : ℝ}
variable {γ : LevelReadings.Index} {T : ℕ → Components n}
variable {F : Retractions}

theorem killed (F : Retractions) (i : Width k) (h : j < k) {x : Label}
    (u : x ∈ Label.dim j) : coeff F k i x = 0 := by
  rw [coeff,LinearMap.comp_apply,LinearMap.comp_apply,slice_vanish F h u,map_zero,map_zero]

theorem to_entries (F : Retractions) (p : ∀ q, 0 < r q) (h : Tendsto r atTop (𝓝 0))
    (u : CanonicalSizeLevel r T) : Entries F r T := by
  obtain ⟨A,memb,decomp,bound⟩ := u
  intro γ a k _ i j
  let V := labels n j
  let L := coeff F k i
  let x := fun t q => power (r q) (degree γ t) * L (A q γ t V)
  have slow (t : ℕ) : Slow r (fun q => power (r q) (-(degree γ k)) * x t q) := by
    rcases lt_or_ge t k with l|l
    · refine slow_drop (slow_zero r) fun q => ?_
      simp only [x,L,killed F i l (memb q γ t V),mul_zero]
    have y : Slow r (fun q => L (A q γ t V)) :=
      (slow_iff p h _).mpr fun ε he => bound ε he γ t V L
    have z : 0 ≤ -(degree γ k) + degree γ t := by
      unfold degree
      have : (k:ℝ) ≤ t := by exact_mod_cast l
      linarith
    refine slow_drop (slow_power p y z) (fun q => ?_)
    rw [power_add (p q),mul_assoc]
  refine slow_drop (slow_sum (Finset.range (n - 2 * order γ + 1))
    (fun t q => power (r q) (-(degree γ k)) * x t q) (fun t _ => slow t)) ?_
  intro q
  rw [decomp q γ a]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  rfl

theorem entries : EntriesClaim := by
  intro F r p h n T
  exact ⟨to_entries F p h,of_entries p h⟩

#print axioms MeanScaling.killed
#print axioms MeanScaling.to_entries
#print axioms MeanScaling.entries
end MeanScaling
