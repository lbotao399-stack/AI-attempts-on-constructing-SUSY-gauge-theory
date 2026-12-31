import MassBridge.Selection

/-! The exact one-point jet on the actual mass has polynomial growth for free under the lower power bound. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}

def actualNotes (D : Notes tr) : Notes tr := { D with z := meanO (restore D) }

theorem restore_covariant (p : Covariant D.R) : Covariant (restore D) :=
  ⟨p.refl,p.par⟩

theorem actual_numbers (p : Covariant D.R) (v : ∀ μ V, D.θ μ V = lrefl (μ-1) V) :
    NumberData (actualNotes D) (exactNumbers (restore D)) :=
  ⟨p,v,exact_mean (restore D),numbers_reflect (restore_covariant p)⟩

theorem actual_powers (f : Floor tr i) (R : Renormalization tr) :
    ScalarPowers tr (exactNumbers R) i := by
  intro V
  obtain ⟨r,e⟩ := LatticeDag.OneMap.exists_dim V
  refine ⟨derivatives r,Eventually.of_forall fun N =>
    (numbers_support R i N V).trans (sampled_orders R e i N),?_⟩
  intro γ _
  apply (poly_growth i f.window R e γ).mono
  filter_upwards [f.band] with N h
  refine ⟨norm_nonneg _,?_⟩
  rw [numbers_at _ _ _ _ _ 0]
  exact own_bound (tr.lattice i N).even
    (good_order (good_poly (tr.a N) 0 (R.ren i N V γ))) h.1 h.2.le (tr.β i N)
    (fun U => bound_ren R i N e h.1 h.2.le U 0 γ)

#print axioms MassBridge.actualNotes
#print axioms MassBridge.restore_covariant
#print axioms MassBridge.actual_numbers
#print axioms MassBridge.actual_powers

end MassBridge
end
