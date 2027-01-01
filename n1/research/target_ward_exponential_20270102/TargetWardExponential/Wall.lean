import TargetWardExponential.Sheet

/-! A closed one-sided constraint transverse to the common diagonal kills every contact. A strictly positive separation margin is unnecessary for smooth tests. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
open TargetContactJets TargetPlaneJets
open scoped ContDiff
variable {ι : Type*} {d : ι → ℕ}
open Filter Topology MeasureTheory
variable {n : ℕ}

def OneSide (f : Local n → ℂ) : Prop :=
  ∃ (g : Local n →L[ℝ] ℝ) (v : Local n), 0 < g v ∧
    (∀ x, g (together n x) = 0) ∧ ∀ y, 0 < g y → f y = 0

theorem flat_wall {f : Local n → ℂ} (h : OneSide f) (a : ContDiff ℝ ∞ f)
    (x : Chart 4) (k : ℕ) : iteratedFDeriv ℝ k f (together n x) = 0 := by
  obtain ⟨g,v,b,r,s⟩ := h
  let c : ℝ → Local n := fun t => together n x + t • v
  have e : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have l : Continuous (fun t => iteratedFDeriv ℝ k f (c t)) :=
    ((contDiff_infty.mp a k).continuous_iteratedFDeriv (m:=k) le_rfl).comp e
  have m : Set.EqOn (fun t => iteratedFDeriv ℝ k f (c t)) (fun _ => 0) (Set.Ioi 0) := by
    intro t ht
    have u : 0 < g (c t) := by
      simp only [c,map_add,map_smul,r,zero_add,smul_eq_mul]
      exact mul_pos ht b
    have w : f =ᶠ[𝓝 (c t)] (fun _ => 0) := by
      filter_upwards [continuousAt_const.eventually_lt g.continuous.continuousAt u] with y hy
      exact s y hy
    change iteratedFDeriv ℝ k f (c t) = 0
    rw [(w.iteratedFDeriv ℝ k).self_of_nhds]
    simp
  have h0 : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by simp
  simpa [c] using m.closure l continuous_const h0

theorem wall_zero (u : Data d) (i : ι) (h : ℤ) {f : Local (d i) → ℂ}
    (w : OneSide f) (a : ContDiff ℝ ∞ f) : diagonal u i h f = 0 := by
  simp [diagonal,sample,flat_wall w a]

def OrderedTests (D : Finset J) (K : Sheet d J) :=
  ∀ s, Crosses D s → ∀ a, K s = some a → OneSide a.test

omit [LinearOrder J] in
theorem closed_separation {K : Sheet d J} {D : Finset J}
    (b : OrderedTests D K) (u : Data d) : Separate D (numbers K u) := by
  intro s c
  cases z : K s with
  | none => exact unused z u
  | some a =>
    rw [used z]
    exact wall_zero _ _ _ (b s c a z) a.smooth

end
end TargetWardExponential

#print axioms TargetWardExponential.OneSide
#print axioms TargetWardExponential.flat_wall
#print axioms TargetWardExponential.wall_zero
#print axioms TargetWardExponential.OrderedTests
#print axioms TargetWardExponential.closed_separation
