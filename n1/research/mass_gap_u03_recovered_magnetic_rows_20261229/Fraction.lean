import Recovered.Signed

/-! Only the signed discrepancy on a measured fraction of the patch is needed. The set can change with accuracy. -/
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
variable {f : X → ℝ} {sampled : X → ℝ → Prop}

def comparison (μ : Measure X) (P : Set X) (sampled : X → ℝ → Prop)
    (f : X → ℝ) (r δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : Set X, MeasurableSet G ∧ G ⊆ P ∧ r*μ.real P ≤ μ.real G ∧
    ∃ y : X → ℝ, IntegrableOn y G μ ∧ (∀ᵐ x ∂μ.restrict G, sampled x (y x)) ∧
      (∫ x in G, y x - f x ∂μ) ≤ δ+ε

theorem fraction_bound (v : comparison μ P sampled f r δ)
    (p : Integrable f μ) (b : ∀ x, 0 ≤ f x)
    (g : ∀ x, ∀ y, sampled x y → m ≤ y) (hm : 0 ≤ m) :
    r * (μ.real P * m) - δ ≤ ∫ x, f x ∂μ := by
  by_contra! h
  let ε := (r * (μ.real P * m) - δ - (∫ x, f x ∂μ))/2
  obtain ⟨G,_,_,w,y,i,t,e⟩ := v ε (by unfold ε; linarith only [h])
  have a : (∫ _ in G, m ∂μ) ≤ ∫ x in G, y x ∂μ :=
    integral_mono_ae (integrable_const _) i (t.mono (fun x u => g x _ u))
  rw [setIntegral_const,smul_eq_mul] at a
  rw [integral_sub i p.integrableOn] at e
  have j := setIntegral_le_integral (s:=G) p (Eventually.of_forall b)
  unfold ε at e
  linarith only [e,h,j,a,mul_le_mul_of_nonneg_right w hm]

omit [IsFiniteMeasure μ] in
theorem direct_comparison (s : MeasurableSet P) {y : X → ℝ}
    (i : IntegrableOn y P μ) (g : ∀ᵐ x ∂μ.restrict P, sampled x (y x))
    (e : (∫ x in P, y x-f x ∂μ) ≤ δ) : comparison μ P sampled f 1 δ :=
  fun _ u => ⟨P,s,Set.Subset.rfl,(one_mul _).le,y,i,g,e.trans (le_add_of_nonneg_right u.le)⟩

#print axioms XuGap.MagneticGrid.Recovered.comparison
#print axioms XuGap.MagneticGrid.Recovered.fraction_bound
#print axioms XuGap.MagneticGrid.Recovered.direct_comparison

end XuGap.MagneticGrid.Recovered
end
