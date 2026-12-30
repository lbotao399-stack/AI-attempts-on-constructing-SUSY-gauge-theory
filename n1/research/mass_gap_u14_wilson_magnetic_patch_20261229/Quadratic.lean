import WilsonPatch.HotWindow

/-!
# Magnetic energy confinement at couplings comparable to the squared side
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

def quadraticTails (c C : ℝ) (n : ℕ) [NeZero n] : Set (Config n) :=
  {A | action A ≤ c*(n:ℝ)^2 ∨ C*(n:ℝ)^2 ≤ action A}

theorem quadratic_measurable (c C : ℝ) (n : ℕ) [NeZero n] :
    MeasurableSet (quadraticTails c C n) :=
  (isClosed_le (action_cont _) continuous_const).measurableSet.union
    (isClosed_le continuous_const (action_cont _)).measurableSet

theorem high_comparison {C : ℝ} (d : 0 < D) (r : D*(n:ℝ)^2 ≤ β)
    (u : ceilingCost K B D / D ≤ C) {A : Config n} (h : C*(n:ℝ)^2 ≤ action A) :
    hotCost K B β n * (n:ℝ)^4 ≤ β * action A := by
  have c := (hot_ceiling d r K B).trans ((div_le_iff₀ d).mp u)
  have q := mul_le_mul_of_nonneg_right c (show 0 ≤ (n:ℝ)^4 by positivity)
  have j := mul_le_mul_of_nonneg_left h (show 0 ≤ D * (n:ℝ)^2 by positivity)
  have t := mul_le_mul_of_nonneg_right r (action_nonneg A)
  linarith only [q,j,t]

theorem quadratic_window (p : PatchChoice) (B : ℝ) (d : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ J : ℕ, ∀ {S : MagneticScales} (Y : Boxes S)
      (l j : ℕ), J ≤ j →
      let b := Y.fixed l j
      D*(b.side:ℝ)^2 ≤ b.β → b.β ≤ B*(b.side:ℝ)^2 →
        stable p b (quadraticTails c C b.side) := by
  obtain ⟨K,J,v⟩ := window_boxes p B
  let c := exp (-coldCost K)
  let C := max (c+1) (ceilingCost K B D / D)
  have a : c < C := lt_of_lt_of_le (by linarith : c < c+1) (le_max_left _ _)
  refine ⟨c,C,Real.exp_pos _,a,J,?_⟩
  intro S Y l j y b r q
  apply v Y l j y q _ (quadratic_measurable _ _ _)
  intro A e
  rcases e with e | e
  · exact Or.inl (e.trans_eq (cold_threshold _ _).symm)
  exact Or.inr (high_comparison d r (le_max_right _ _) e)

#print axioms XuGap.MagneticGrid.WilsonPatch.quadraticTails
#print axioms XuGap.MagneticGrid.WilsonPatch.quadratic_measurable
#print axioms XuGap.MagneticGrid.WilsonPatch.high_comparison
#print axioms XuGap.MagneticGrid.WilsonPatch.quadratic_window

end XuGap.MagneticGrid.WilsonPatch
