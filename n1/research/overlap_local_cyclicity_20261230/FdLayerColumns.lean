import FdLayerTarget
import ToVSpace
import FdPlaneEnd

/-!
# Cyclicity via finite relations between the original Gram columns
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
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I} {K : I → I → ℂ}
variable {τ : ℝ} {f : Test} {u i b e : I} {D : Set I}

theorem word_dense (B : T.U.BorelCalculus) (c : Core T (Submodule.span ℂ (Set.range E))) :
    Dense (Submodule.span ℂ (Set.range (fun i => (E i : T.H))) : Set T.H) := by
  have e := graph_total B c
  intro y
  refine closure_mono ?_ (e y)
  rintro _ ⟨v,hv,rfl⟩
  change (v : T.H) ∈ Submodule.span ℂ (Set.range (fun i => (E i : T.H)))
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ _ hx

theorem column_unique {E : I → T.H} (d : Dense (Submodule.span ℂ (Set.range E) : Set T.H))
    {v w : T.H} (g : ∀ i, ⟪E i,v⟫_ℂ = ⟪E i,w⟫_ℂ) : v = w := by
  have h : ∀ y ∈ Submodule.span ℂ (Set.range E), ⟪y,v⟫_ℂ = ⟪y,w⟫_ℂ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact g i
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left,inner_add_left,hx,hy]
    | smul a x _ hx => rw [inner_smul_left,inner_smul_left,hx]
  have r : ⟪v-w,v⟫_ℂ = ⟪v-w,w⟫_ℂ :=
    closure_minimal (show (Submodule.span ℂ (Set.range E) : Set T.H) ⊆
      {y | ⟪y,v⟫_ℂ = ⟪y,w⟫_ℂ} from fun y hy => h y hy)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      (d (v-w))
  have p : ⟪v-w,v-w⟫_ℂ = 0 := by rw [inner_sub_right,r,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp p)

theorem cover_columns {E : I → T.H} (d : Dense (Submodule.span ℂ (Set.range E) : Set T.H))
    (g : ∀ i b, ⟪E i,E b⟫_ℂ = K i b) {M : Submodule ℂ T.H}
    (a : ∀ b ∈ D, E b ∈ M) (b : I)
    (h : (fun i => K i b) ∈ Submodule.span ℂ ((fun c i => K i c) '' D)) : E b ∈ M := by
  have k (z : I → ℂ) (hz : z ∈ Submodule.span ℂ ((fun c i => K i c) '' D)) :
      ∃ v ∈ M, ∀ i, ⟪E i,v⟫_ℂ = z i := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u,hu,rfl⟩ := hz
      exact ⟨E u,a u hu,fun i => g i u⟩
    | zero => exact ⟨0,M.zero_mem,fun i => inner_zero_right _⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,eu⟩ := hx
      obtain ⟨v,hv,ev⟩ := hy
      exact ⟨u+v,M.add_mem hu hv,fun i => by rw [inner_add_right,eu,ev];rfl⟩
    | smul c x _ hx =>
      obtain ⟨u,hu,eu⟩ := hx
      exact ⟨c • u,M.smul_mem c hu,fun i => by rw [inner_smul_right,eu];rfl⟩
  obtain ⟨v,hv,p⟩ := k _ h
  exact (column_unique (T := T) d (v := v) (w := E b) (fun i => (p i).trans (g i b).symm)) ▸ hv

#print axioms FieldReconstruction.word_dense
#print axioms FieldReconstruction.column_unique
#print axioms FieldReconstruction.cover_columns
end FieldReconstruction
