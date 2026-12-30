import PhysicalSector.JetRows
import PhysicalSector.SuperInterpolation

/-! A free identity has zero symbol in its first word length. This
implication uses the actual nonlinear evaluation on every free solution. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

theorem symbol_null (p : Raw)
    (h : ∀ Φ : Smooth, Φ.Free → FreeAlgebra.lift ℂ (stripped Φ 0) p = 0) :
    jetSymbol p = 0 := by
  obtain ⟨s, hs⟩ := finite_reading p
  obtain ⟨m,A,v,a⟩ := rows_finite (fun i : ↥s => gaugeSymbol i.val)
    componentAt component_separates (maxwellRows s) (sample_curvature s)
  obtain ⟨n,u,w,b⟩ := rows_finite (fun i : ↥s => weylSymbol i.val)
    componentAt component_separates (diracRows s) (sample_gluino s)
  have z := free_super_values p h (B := fun j => (A j).val) (fun j => (A j).property) v
    (u := fun j => (u j).val) (fun j => (u j).property) w
  refine Eq.trans (hs _ _ ?_) z
  intro k hk
  exact congrArg₂ (· + ·) (congrArg (ev : Lett →ₗ[ℂ] Alg) (a ⟨k,hk⟩))
    (congrArg (od : Lett →ₗ[ℂ] Alg) (b ⟨k,hk⟩))

theorem first_symbol {N : ℕ} (p : Fin (N+1) → Raw) (hp : ∀ j, p j ∈ lengthSpace j.val)
    (k : Fin (N+1)) (hk : ∀ j, j < k → p j = 0)
    (h : ∀ Φ : Smooth, Φ.Free → Φ.value (∑ j, p j) = 0) :
    jetSymbol (p k) = 0 :=
  symbol_null _ (leading_jet p hp k hk h)

#print axioms PhysicalSector.symbol_null
#print axioms PhysicalSector.first_symbol
end PhysicalSector
