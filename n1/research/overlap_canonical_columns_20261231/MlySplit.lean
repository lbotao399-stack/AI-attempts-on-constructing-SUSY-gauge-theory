import MlyClaim

/-!
# No compatibility between the retractions is needed for telescoping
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

variable (F : Retractions)

theorem retractions : RetractionClaim := by
  choose f h using fun k => (Label.dim k).subtype.exists_leftInverse_of_injective
    (Label.dim k).ker_subtype
  exact ⟨⟨f,h⟩⟩

theorem cut_fix {x : Label} (h : x ∈ Label.dim k) : cut F k x = x := by
  have e := DFunLike.congr_fun (F.fixes k) ⟨x,h⟩
  exact congrArg Subtype.val e

theorem slice_mem (k : ℕ) (x : Label) : slice F k x ∈ Label.dim k := by
  cases k with
  | zero => exact (F.back 0 x).property
  | succ k =>
    exact (Label.dim (k+1)).sub_mem (F.back _ x).property
      (labelDim_mono (Nat.le_succ _) (F.back k x).property)

theorem slice_vanish (h : j < k) {x : Label} (p : x ∈ Label.dim j) :
    slice F k x = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [slice,LinearMap.sub_apply,cut_fix F (labelDim_mono h.le p),
      cut_fix F (labelDim_mono (Nat.le_of_lt_succ h) p),sub_self]

theorem telescope (x : Label) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), slice F j x = cut F k x := by
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,slice,LinearMap.sub_apply,add_sub_cancel]

theorem reconstruct {x : Label} (p : x ∈ Label.dim k) :
    ∑ j ∈ Finset.range (k+1), slice F j x = x := (telescope F x k).trans (cut_fix F p)

theorem coords (k : ℕ) (x : Label) :
    ∑ i, coeff F k i x • (labels k i : Label) = slice F k x := by
  have h := congrArg (Label.dim k).subtype ((labels k).sum_repr (F.back k (slice F k x)))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (cut_fix F (slice_mem F k x))

#print axioms MeanScaling.retractions
#print axioms MeanScaling.cut_fix
#print axioms MeanScaling.slice_mem
#print axioms MeanScaling.slice_vanish
#print axioms MeanScaling.telescope
#print axioms MeanScaling.reconstruct
#print axioms MeanScaling.coords
end MeanScaling
