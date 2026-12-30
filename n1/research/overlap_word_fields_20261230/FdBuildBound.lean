import FdBuildClaim
import FdDomainEnd

/-!
# Transfer one-sided scalar estimates with the same constants and loss of energy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

variable {b : MatrixForm T} {F : OperatorField T}

theorem diagonal_norm (u : T.U.smooth) {C : ℝ} (p : 0 ≤ C)
    (h : ‖⟪(u : T.H),(u : T.H)⟫_ℂ‖ ≤ C * ‖(u : T.H)‖) : ‖(u : T.H)‖ ≤ C := by
  rcases (norm_nonneg (u : T.H)).eq_or_lt with k|k
  · exact k.symm.le.trans p
  · apply le_of_mul_le_mul_right _ k
    simpa [inner_self_eq_norm_sq_to_K,sq] using h

theorem represented_bound (s : ScalarBound T b) (r : Represents T b F) :
    Bound (withField T F) := by
  intro V
  obtain ⟨N,C,S,p,d⟩ := s V
  refine ⟨N,C,S,fun f v => ?_⟩
  have a := d f v (F V f v)
  rw [r] at a
  exact diagonal_norm (F V f v) (mul_nonneg
    (mul_nonneg p (apply_nonneg _ _)) (norm_nonneg _)) a

theorem zero_graph (s : ∀ V, ∃ N, ∀ k, GraphOrder T b V N k) :
    ScalarBound T b := by
  intro V
  obtain ⟨N,d⟩ := s V
  obtain ⟨C,S,p,u⟩ := d 0
  refine ⟨N,C,S,p,?_⟩
  simpa [PoincareRep.energy] using u

theorem represented_orders (s : ∀ V, ∃ N, ∀ k, GraphOrder T b V N k) (r : Represents T b F) :
    EnergyBound (withField T F) := by
  intro V
  obtain ⟨N,d⟩ := s V
  refine ⟨N,fun k => ?_⟩
  obtain ⟨C,S,p,u⟩ := d k
  refine ⟨C,S,fun f v => ?_⟩
  have a := u f v (T.U.energy k (F V f v))
  rw [r,graph_symm,add_comm N k] at a
  exact diagonal_norm (T.U.energy k (F V f v)) (mul_nonneg
    (mul_nonneg p (apply_nonneg _ _)) (norm_nonneg _)) a

#print axioms FieldReconstruction.diagonal_norm
#print axioms FieldReconstruction.represented_bound
#print axioms FieldReconstruction.zero_graph
#print axioms FieldReconstruction.represented_orders
end FieldReconstruction
