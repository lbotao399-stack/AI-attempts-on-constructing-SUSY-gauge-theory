import FdConePoint
import ToVPTime

/-!
# An almost-everywhere estimate across the coincident-time locus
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

theorem cone_bound (d : ConeData K D b g X H M) (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j)
    {v w : T.H} (a : ∀ u ∈ D, ⟪w,E u⟫_ℂ = 0)
    (h : v ∈ Submodule.span ℂ (Set.range E)) :
    ‖⟪v,E b⟫_ℂ‖ ≤ (∫ x, ‖g x‖) * (‖v-w‖ * M) := by
  obtain ⟨p,c,y,t⟩ := cone_span d r h
  rw [y,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (cone_weighted d p c).norm ((cone_integrable d).norm.mul_const _)
  filter_upwards [OSInsertion.distinct_time (n := n)] with x hx
  by_cases e : g x = 0
  · simp [e]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (cone_pointwise d r a c t e hx) (norm_nonneg _)

theorem cone_annihilates (d : ConeData K D b g X H M) (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j)
    (s : Dense (Submodule.span ℂ (Set.range E) : Set T.H)) {w : T.H}
    (a : ∀ u ∈ D, ⟪w,E u⟫_ℂ = 0) : ⟪w,E b⟫_ℂ = 0 := by
  obtain ⟨v,h,t⟩ := mem_closure_iff_seq_limit.mp (s w)
  have z := ((tendsto_iff_norm_sub_tendsto_zero.mp t).mul_const M).const_mul (∫ x, ‖g x‖)
  rw [zero_mul,mul_zero] at z
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto'
    (t.inner (tendsto_const_nhds (x := E b))).norm z fun i => cone_bound d r a (h i))

#print axioms FieldReconstruction.cone_bound
#print axioms FieldReconstruction.cone_annihilates
end FieldReconstruction
