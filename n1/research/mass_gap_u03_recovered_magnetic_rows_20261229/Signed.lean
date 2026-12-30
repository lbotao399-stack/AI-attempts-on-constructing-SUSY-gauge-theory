import Recovered.Excess

/-! A scalar limit on the patch and uniform control of the negative tail suffice. Positive spikes are allowed. -/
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

def debit (r : ℝ) (x : ℝ) := max (-r) x - x

theorem debit_cost {f : X → ℝ} (p : Integrable f μ) (r : ℝ) :
    (∫ x, max (-r) (f x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, debit r (f x) ∂μ := by
  have g : Integrable (fun x => max (-r) (f x)) μ := (integrable_const _).sup p
  unfold debit
  rw [integral_sub g p]
  ring

def signed_test (h : ∀ j, IntegrableOn (F j) P μ)
    (v : ∀ᵐ x ∂μ.restrict P, ∀ q : x ∈ P, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, Y x q j ≤ F j x + ε)
    (price : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, (∫ x in P, F j x ∂μ) ≤ b+ε)
    (tail : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 ≤ r ∧
      ∀ᶠ j in atTop, (∫ x in P, debit r (F j x) ∂μ) ≤ δ + ε) :
    Test μ P Y (b+δ) where
  readings := F
  integrable := h
  above := v
  budget := by
    intro ε p
    obtain ⟨r,g,e⟩ := tail _ (half_pos p)
    refine ⟨r,g,((price _ (half_pos p)).and_eventually e).mono ?_⟩
    intro j t
    rw [debit_cost (h j)]
    linarith only [t.1,t.2]

def weak_test (h : ∀ j, IntegrableOn (F j) P μ)
    (v : ∀ᵐ x ∂μ.restrict P, ∀ q : x ∈ P, ∀ j, Y x q j = F j x)
    (price : Tendsto (fun j => ∫ x in P, F j x ∂μ) atTop (𝓝 b))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 ≤ r ∧
      ∀ᶠ j in atTop, (∫ x in P, debit r (F j x) ∂μ) ≤ ε) :
    Test μ P Y b := by
  have e : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, (∫ x in P, F j x ∂μ) ≤ b+ε := by
    intro ε p
    exact ((price.eventually (eventually_lt_nhds
      (show b < b+ε by linarith only [p]))).mono (fun _ g => le_of_lt g)).frequently
  have p := signed_test (Y:=Y) (δ:=0) h (by
    filter_upwards [v] with x g
    intro q ε t
    exact Eventually.of_forall (fun j => (g q j).trans_le (le_add_of_nonneg_right t.le)))
    e (by simpa only [zero_add] using tail)
  rwa [add_zero] at p

#print axioms XuGap.MagneticGrid.Recovered.debit
#print axioms XuGap.MagneticGrid.Recovered.debit_cost
#print axioms XuGap.MagneticGrid.Recovered.signed_test
#print axioms XuGap.MagneticGrid.Recovered.weak_test

end XuGap.MagneticGrid.Recovered
end
