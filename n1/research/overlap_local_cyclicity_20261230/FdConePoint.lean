import FdConeShrink
import FdConeSpan

/-!
# Scalar bounds for all finite bras against a vector orthogonal to the ordered words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {n : ℕ} {E : I → T.H} {K : I → I → ℂ} {b : I} {D : Set I}
variable {g : (Fin n → E4) → ℂ} {X : Set (Fin n → E4)} {H : I → (Fin n → E4) → ℂ} {M : ℝ}

open OSInsertion

theorem cone_pointwise (d : ConeData K D b g X H M) (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j)
    {v w : T.H} (a : ∀ u ∈ D, ⟪w,E u⟫_ℂ = 0)
    {p : (Fin n → E4) → ℂ} (k : ContinuousOn p X)
    (t : ∀ u h, Ordinary X h → (∀ i, K i u = OSInsertion.average (tensor h) (H i)) →
      ⟪v,E u⟫_ℂ = OSInsertion.average (tensor h) p)
    {x : Fin n → E4} (hx : g x ≠ 0) (j : Function.Injective (fun i => x i 0)) :
    ‖p x‖ ≤ ‖v-w‖ * M := by
  have m : IsCompact (tsupport g) :=
    d.compact.of_isClosed_subset (isClosed_tsupport _) (d.inside.trans interior_subset)
  obtain ⟨f,s,-,q⟩ := family m d.inside
  obtain ⟨o,l⟩ := q x (subset_tsupport g hx)
  apply le_of_tendsto (limit_avg d.compact l k).norm
  filter_upwards [time_boxes (s x) (d.positive x hx) j] with i hi
  obtain ⟨u,hu,z,e⟩ := d.boxes _ (o i) hi
  have b : ‖E u‖ ≤ M := by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),r]; exact z
  have eq : ⟪v-w,E u⟫_ℂ = ⟪v,E u⟫_ℂ := by rw [inner_sub_left,a u hu,sub_zero]
  rw [← t u _ (o i) e,← eq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

#print axioms FieldReconstruction.cone_pointwise
end FieldReconstruction
