import Recovered.Clip

/-! A single integrated test with control of the negative tail. No regularity of the chosen frame is needed. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {P : Set X} {F : ℕ → X → ℝ} {Y : ∀ x ∈ P, ℕ → ℝ}
variable {b m r δ : ℝ}

def approaches (P : Set X) (Y : ∀ x ∈ P, ℕ → ℝ) (m : ℝ) : Prop :=
  ∀ x, ∀ q : x ∈ P, ∃ v : ℝ, m ≤ v ∧ Tendsto (Y x q) atTop (𝓝 v)

structure Test (μ : Measure X) (P : Set X) (Y : ∀ x ∈ P, ℕ → ℝ) (b : ℝ) where
  readings : ℕ → X → ℝ
  integrable : ∀ j, IntegrableOn (readings j) P μ
  above : ∀ᵐ x ∂μ.restrict P, ∀ q : x ∈ P, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, Y x q j ≤ readings j x + ε
  budget : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 ≤ r ∧
    ∃ᶠ j in atTop, (∫ x in P, max (-r) (readings j x) ∂μ) ≤ b+ε

omit [IsFiniteMeasure μ] in
theorem test_point (s : MeasurableSet P) (t : Test μ P Y b) (g : approaches P Y m) :
    ∀ᵐ x ∂μ.restrict P, ∀ a < m, ∀ᶠ j in atTop, a < t.readings j x := by
  filter_upwards [ae_restrict_mem s,t.above] with x q p
  intro a u
  obtain ⟨v,w,e⟩ := g x q
  have h : 0 < (m-a)/2 := by linarith only [u]
  have y := e.eventually (eventually_gt_nhds (show a+(m-a)/2 < v by linarith only [u,w]))
  filter_upwards [y,p q _ h] with j f z
  linarith only [show a+(m-a)/2 < Y x q j from f,z]

theorem test_bound (s : MeasurableSet P) (t : Test μ P Y b)
    (g : approaches P Y m) (h : 0 ≤ m) : μ.real P*m ≤ b := by
  by_contra! u
  obtain ⟨r,hr,p⟩ := t.budget ((μ.real P*m-b)/2) (by linarith only [u])
  have v := clip_limit t.integrable h hr (test_point s t g)
  have f : μ.real P*m ≤ b+(μ.real P*m-b)/2 := by
    refine le_of_tendsto_of_frequently v (p.mono ?_)
    intro j a
    exact (integral_mono (clip_int (t.integrable j) m r)
      (show IntegrableOn (fun x => max (-r) (t.readings j x)) P μ from
        (integrable_const (-r)).sup (t.integrable j))
      (fun _ => min_le_right _ _)).trans a
  linarith only [f,u]

#print axioms XuGap.MagneticGrid.Recovered.approaches
#print axioms XuGap.MagneticGrid.Recovered.Test
#print axioms XuGap.MagneticGrid.Recovered.test_point
#print axioms XuGap.MagneticGrid.Recovered.test_bound

end XuGap.MagneticGrid.Recovered
end
