import ExactContacts.EvenSpectrum
import ExactContacts.NativeGauge

/-!
# The actual overlap kernel in the original slot coordinates

The map flatten is the physical linear equivalence. The orthogonal
complement uses its transported Hermitian form.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

theorem slot_action (A : Config n) (u : Fields n) :
    flatten n (bandDirac (fineOccupied (seam A) 1) u) =
      Magnetic.overlap A *ᵥ flatten n u := by
  rw [physical_dirac,flatten_onFields,overlap_eq]

variable {A : Config n} (d : ColumnControl s C (fineOccupied (seam A) 1))
include d

theorem slot_missing (u : Fields n) :
    u ∈ missing (fineOccupied (seam A) 1) ↔ Magnetic.overlap A *ᵥ flatten n u = 0 := by
  rw [← d.kernel,LinearMap.mem_ker,← slot_action,← map_zero (flatten n),(flatten n).injective.eq_iff]

theorem kernel_map :
    Submodule.map (flatten n).toLinearMap (missing (fineOccupied (seam A) 1)) =
      LinearMap.ker (Magnetic.overlap A).mulVecLin := by
  ext v
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  obtain ⟨u,rfl⟩ := (flatten n).surjective v
  constructor
  · rintro ⟨w,r,e⟩
    rw [← show flatten n w = flatten n u from e]
    exact (slot_missing d _).mp r
  exact fun a => ⟨u,(slot_missing d _).mpr a,rfl⟩

theorem physical_four :
    finrank ℂ (LinearMap.ker (Magnetic.overlap A).mulVecLin) = 4 ∧
    ∀ v, Magnetic.overlap A *ᵥ v = 0 → chir *ᵥ v = v := by
  refine ⟨((flatten n).ofSubmodules _ _ (kernel_map d)).finrank_eq.symm.trans d.four,?_⟩
  intro v
  obtain ⟨u,rfl⟩ := (flatten n).surjective v
  intro a
  have e : u ∈ physicalPlus n := ((slot_missing d u).mpr a).2
  rw [← flatten_onFields,← reflection_chir,Submodule.reflection_mem_subspace_eq_self e]

theorem physical_reduced (w : Slot n → ℂ)
    (h : ∀ v : Slot n → ℂ, Magnetic.overlap A *ᵥ v = 0 → star v ⬝ᵥ w = 0) :
    (s.ε / 192 / n)^2 * ∑ i, ‖w i‖^2 ≤ ∑ i, ‖(Magnetic.overlap A *ᵥ w) i‖^2 := by
  obtain ⟨u,rfl⟩ := (flatten n).surjective w
  have a : u ∈ (missing (fineOccupied (seam A) 1))ᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
    rw [flatten_inner]
    exact h _ ((slot_missing d v).mp hv)
  rw [← slot_action,← flatten_norm_sq,← flatten_norm_sq,← mul_pow,div_div]
  exact pow_le_pow_left₀ (by have := s.shift.1; positivity) (d.reduced u a) _

end ExactContacts.Marked
