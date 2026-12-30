import VryClaim
import EbTEnd

/-!
# Weak tests on two finite sums and a uniform estimate for moving both arguments
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction WordShift SlabTransfer
open SlabCoefficients SlabDensity SlabTrace InsertionEstimate
namespace MovingSlabs
variable {T : Theory}

variable {I : Type} {G : I → I → ℂ} {a : ℕ → SlabDensity.Pair I}
    {E : I → T.U.smooth} {R : ℝ}

theorem mul_seq {u : ℕ → ℂ} (h : CauchySeq u) (c : ℂ) : CauchySeq (fun n => c*u n) := by
  obtain ⟨_,f⟩ := cauchySeq_tendsto_of_complete h
  exact (f.const_mul c).cauchySeq

theorem weak_sum (h : Weak G a) (x y : I →₀ ℂ) :
    CauchySeq (fun n => form G x ((a n).A y)) := by
  induction x using OsReflection.generate with
  | zero => simp [form,cauchySeq_const]
  | add u v i j => simp only [OsReflection.add_left];exact i.add j
  | scale c u i => simp only [OsReflection.smul_left];exact mul_seq i _
  | single i =>
    induction y using OsReflection.generate with
    | zero => simp [form,cauchySeq_const]
    | add u v i j => simp only [map_add,OsReflection.add_right];exact i.add j
    | scale c u i => simp only [map_smul,OsReflection.smul_right];exact mul_seq i _
    | single j => exact h i j

theorem compare (g : Gram E G) {b : SlabDensity.Pair I} (h : Board G b R)
    (x y u v : I →₀ ℂ) :
    dist (form G x (b.A y)) (form G u (b.A v)) ≤
      ‖q E x - q E u‖ * (R * ‖q E y‖) + ‖q E u‖ * (R * ‖q E y - q E v‖) := by
  have e := SlabFields.estimate (gram g) h.rate h.1 h.growth
  refine (dist_triangle _ (form G u (b.A y)) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm,← gram g,← gram g,← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (e y) (norm_nonneg _))
  rw [dist_eq_norm,← gram g,← gram g,← inner_sub_right,← map_sub,← map_sub,← map_sub]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (e (y-v)) (norm_nonneg _))

#print axioms MovingSlabs.mul_seq
#print axioms MovingSlabs.weak_sum
#print axioms MovingSlabs.compare
end MovingSlabs
