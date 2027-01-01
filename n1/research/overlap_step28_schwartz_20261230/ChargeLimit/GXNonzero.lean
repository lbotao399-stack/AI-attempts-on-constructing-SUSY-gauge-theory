import ChargeLimit.GXComplete

/-! The actual full matrices are invertible at the vacuum. Each logarithmic ratio has a genuine nonzero denominator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z)
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [DecidableEq M]
  {σ τ : Equiv.Perm M} {p : M → Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}
variable {P : Jet I I} {F : Symbol I} {f : ℝ → ℝ → Mat (M × I) (M × I)}

lemma Realizes.nonsingular [DecidableEq I] (hf : Realizes f P p σ h w)
    (hi : ∀ u, P.base 1 h u * F 1 h u = 1) :
    (f 0 0).det ≠ 0 := by
  rw [Data2.value hf,flat,slot_stay]
  exact Matrix.det_ne_zero_of_left_inverse (ident (P:=fun k => F 1 h (p k))
    (fun k => _root_.mul_eq_one_comm.mp (hi _)))

lemma nonzero (N : ℕ+) (c : Root) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    (ghostMatrix N c i j h d 0 0).det ≠ 0 ∧ (vectorMatrix N c i j h d 0 0).det ≠ 0 := by
  constructor
  · exact (ghost_ok N c i j h d).nonsingular (F:=scalarInv)
      (fun _ => scalar_inverse _ _ (Or.inl hh))
  apply (vector_ok N c i j hh d).nonsingular (F:=vectorInv)
  intro u
  rw [vector_flat]
  exact vector_inverse (Or.inl hh)

end ChargeLimit.VectorLoop.FiniteDet
