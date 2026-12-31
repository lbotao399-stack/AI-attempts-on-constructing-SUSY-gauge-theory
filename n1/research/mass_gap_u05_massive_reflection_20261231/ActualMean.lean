import MassBridge.ActualJets

/-! Linearity and odd vanishing after exact centering, at the same sea used for every product. -/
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

theorem mean_linear_on (R : Renormalization tr) (i N : ℕ) (V : Label) :
    IsLinearMap ℂ (meanO R i N V) := by
  constructor
  · intro f g
    simp only [exact_mean, averagedNumber, Finsupp.sum, profile_add, SchwartzMap.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
  · intro c f
    simp only [exact_mean, averagedNumber, Finsupp.sum, profile_smul, SchwartzMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro γ _
    ring

theorem actual_conventions (h : Conventions D) : Conventions (actualNotes D) := by
  refine ⟨h.span,h.theta_theta,h.orbit,?_,mean_linear_on (restore D)⟩
  intro V hV
  obtain ⟨p,hp,_⟩ := h.parity V hV
  refine ⟨p,hp,?_⟩
  intro hn i N f
  have e : p = 1 := (show ∀ q : ZMod 2, q ≠ 0 → q = 1 by decide) p hn
  subst p
  exact expect_odd _ _ fun U => order_parity (smear_par (restore D) i N (hp i N) f U)

theorem actual_grid (h : Grid D) : Grid (actualNotes D) := ⟨h.pos,h.sites,h.cells⟩

#print axioms MassBridge.mean_linear_on
#print axioms MassBridge.actual_conventions
#print axioms MassBridge.actual_grid

end MassBridge
end
