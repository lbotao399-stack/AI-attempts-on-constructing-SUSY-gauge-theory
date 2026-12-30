import FdLayerInterior
import FdLayerLinear

/-!
# Extension of the scalar column equality to finite testing words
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

theorem layer_span (s : ShiftedWords B C E) (r : Matches E (traceKernel J) A)
    (q : TraceZero A) (d : SharpBound A) (v : T.H)
    (g : ∀ i, ⟪(E i : T.H),v⟫_ℂ = ∫ t, layerEntry C J τ V f u i t)
    (w : T.U.smooth) (h : w ∈ Submodule.span ℂ (Set.range E)) :
    ⟪(w : T.H),v⟫_ℂ = ∫ t, layerPair B A τ V f (E u) w t := by
  have a := layer_integrable B q d τ V f (E u)
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    rw [layer_match s r,g]
  | zero =>
    have z : layerPair B A τ V f (E u) 0 = 0 := by
      funext t
      simp [layerPair]
    simp [z]
  | add x y _ _ p k =>
    rw [Submodule.coe_add,inner_add_left,p,k,layer_add]
    exact (integral_add (a x) (a y)).symm
  | smul c x _ p =>
    rw [Submodule.coe_smul,inner_smul_left,p,layer_smul,integral_const_mul]

#print axioms FieldReconstruction.layer_span
end FieldReconstruction
