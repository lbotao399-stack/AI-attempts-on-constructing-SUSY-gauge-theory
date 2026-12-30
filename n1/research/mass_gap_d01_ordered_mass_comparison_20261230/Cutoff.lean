import OrderedMass.Original
import Map.VacuumNonzero

/-! Convergence and the shorter-word estimate from the same coefficient budgets. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}
variable {φ : ℂ → ℂ} {a b : ℝ} {S : Word → Prop}

theorem vacuum_reference (tr : Trajectory) (i N : ℕ) :
    vac (massless tr) i N ≠ 0 :=
  XuGap.actualU2_original_denominator_nonzero
    ⟨tr.lattice i N,tr.a N,tr.a_pos N,tr.β i N,tr.β_nonneg i N⟩

def CoefficientWindow (R : Renormalization tr) (z : Subtraction) (D : Notes tr)
    (i : ℕ) (S : Word → Prop) : Prop :=
  ∃ (K : ℝ) (a b : ℕ → ℝ), 0 ≤ K ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, ∃ φ, vacuumInput tr i N φ (b N) ∧
      ∀ w, S w → wordInput R z D i N φ (a N) K w

theorem CoefficientWindow.test (h : CoefficientWindow R z D i S) :
    Window R z D i S := by
  obtain ⟨K,a,b,_,ha,hb,h⟩ := h
  refine ⟨fun N => a N + K*b N, ?_, ?_⟩
  · simpa only [mul_zero, add_zero] using ha.add (hb.const_mul K)
  filter_upwards [h,hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with N h hN
  obtain ⟨φ,hφ,h⟩ := h
  intro w hw
  exact original_test (vacuum_reference _ _ _) hN hφ (h w hw)

theorem CoefficientWindow.bound (h : CoefficientWindow R z D i S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ w, S w → ‖wordO D.R D.z i N w‖ ≤ K := by
  obtain ⟨K,a,b,hK,_,_,h⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N h
  obtain ⟨φ,_,h⟩ := h
  intro w hw
  exact original_bound (vacuum_reference _ _ _) (h w hw)

#print axioms OrderedMass.vacuum_reference
#print axioms OrderedMass.CoefficientWindow
#print axioms OrderedMass.CoefficientWindow.test
#print axioms OrderedMass.CoefficientWindow.bound

end OrderedMass
end
