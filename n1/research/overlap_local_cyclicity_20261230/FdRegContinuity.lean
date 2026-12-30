import FdRegClaim

/-!
# The reflected Gram identity implies norm continuity, including equal-time limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {I : Type} {n : ℕ} {a b : I} {K : I → I → ℂ} {E : I → T.H}
variable {g p q : (Fin n → E4) → ℂ} {X W : Set (Fin n → E4)}
variable {Z : ((Fin n → E4) × (Fin n → E4)) → ℂ} {u : (Fin n → Test) → I}

theorem vector_continuity {Y : (Fin n → E4) → T.H} (z : ContinuousOn Z (W ×ˢ W))
    (h : X ⊆ W) (e : ∀ x ∈ X, ∀ y ∈ X, ⟪Y x,Y y⟫_ℂ = Z (x,y)) : ContinuousOn Y X := by
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have d : ContinuousOn (fun y => Z (y,y)) X :=
    z.comp (continuous_id.prodMk continuous_id).continuousOn fun _ l => ⟨h l,h l⟩
  have k : ContinuousOn (fun y => Z (y,x)) X :=
    z.comp (continuous_id.prodMk continuous_const).continuousOn fun _ l => ⟨h l,h hx⟩
  have j : ContinuousOn (fun y => Z (x,y)) X :=
    z.comp (continuous_const.prodMk continuous_id).continuousOn fun _ l => ⟨h hx,h l⟩
  have a := (((d x hx).tendsto.sub (j x hx).tendsto).sub
    ((k x hx).tendsto.sub (tendsto_const_nhds (x := Z (x,x)))))
  simp only [sub_self,sub_zero] at a
  have l := ((Complex.continuous_re.tendsto _).comp a).sqrt
  rw [Complex.zero_re,Real.sqrt_zero] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_sub_right,inner_sub_left,inner_sub_left,
    e y hy y hy,e x hx y hy,e y hy x hx,e x hx x hx]
  rfl

#print axioms FieldReconstruction.vector_continuity
end FieldReconstruction
