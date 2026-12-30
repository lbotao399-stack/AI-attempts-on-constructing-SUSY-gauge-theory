import FdLayerClaim
import FdHeatDeriv
import ToVSpace
import FdPlaneDense

/-!
# Evaluate an ordered pair of heat factors on the atom family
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

def layerPair (B : T.U.BorelCalculus) (A : MatrixForm T) (τ : ℝ) (V : T.L) (f : Test)
    (v w : T.U.smooth) (t : ℝ) : ℂ :=
  if h : 0 < t ∧ t < τ then
    A V (Deriv.tr (-clock t) f) (warm B (sub_pos.mpr h.2) v) (warm B h.1 w)
  else 0

theorem shifted_atom (s : ShiftedWords B C E) {t : ℝ} (h : 0 < t) (i : I) :
    warm B h (E i) = E (C t.toNNReal i) := by
  apply Subtype.ext
  have z := s t.toNNReal (Real.toNNReal_pos.mpr h) i
  rw [Real.coe_toNNReal _ h.le] at z
  exact z

theorem layer_match (s : ShiftedWords B C E) (r : Matches E (traceKernel J) A)
    (τ : ℝ) (V : T.L) (f : Test) (u i : I) :
    layerPair B A τ V f (E u) (E i) = layerEntry C J τ V f u i := by
  funext t
  unfold layerPair layerEntry
  split_ifs with h
  · rw [shifted_atom s,shifted_atom s,plane_entry r]
    rfl
  rfl

theorem layer_off (z : OrthogonalTest B A F) (τ : ℝ) (V : T.L) (f : Test)
    {v w : T.U.smooth} (a : (v : T.H) ∈ EuclideanTotal.space (withField T F))
    (d : (w : T.H) ∈ (EuclideanTotal.space (withField T F))ᗮ) :
    layerPair B A τ V f v w = 0 := by
  funext t
  unfold layerPair
  split_ifs with h
  · exact z.1 _ _ v w (sub_pos.mpr h.2) h.1 a d _ _ rfl rfl
  rfl

#print axioms FieldReconstruction.layerPair
#print axioms FieldReconstruction.shifted_atom
#print axioms FieldReconstruction.layer_match
#print axioms FieldReconstruction.layer_off
end FieldReconstruction
