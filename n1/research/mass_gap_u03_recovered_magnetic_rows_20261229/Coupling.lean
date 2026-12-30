import Recovered.Fraction

/-! A signed comparison of two unnormalized columns on any sufficiently large measured subset. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {P : Set X} {f v : X → ℝ} {samples : X → ℝ → ℝ → Prop}
variable {r c θ b : ℝ}
def coupled (μ : Measure X) (P : Set X) (samples : X → ℝ → ℝ → Prop)
    (f v : X → ℝ) (r c θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ G : Set X, MeasurableSet G ∧ G ⊆ P ∧ r * μ.real P ≤ μ.real G ∧
      ∃ h : X → ℝ, IntegrableOn h G μ ∧
        (∀ᵐ x ∂μ.restrict G, ∃ y z : ℝ, samples x y z ∧
          y - f x + c * (v x - z) ≤ h x) ∧
        (∫ x in G, h x ∂μ) ≤ θ * (∫ x in G, v x ∂μ) + ε

omit [IsFiniteMeasure μ] in
theorem paired_gain {G : Set X} {ε : ℝ} (F : Integrable f μ) (V : Integrable v μ)
    (price : ∀ x y z, samples x y z → c*z ≤ y)
    {h : X → ℝ} (H : IntegrableOn h G μ)
    (s : ∀ᵐ x ∂μ.restrict G, ∃ y z, samples x y z ∧ y - f x + c*(v x - z) ≤ h x)
    (e : (∫ x in G, h x ∂μ) ≤ θ * (∫ x in G, v x ∂μ) + ε) :
    (c-θ)*(∫ x in G, v x ∂μ) ≤ (∫ x in G, f x ∂μ)+ε := by
  have t : (∫ x in G, c*v x - f x ∂μ) ≤ ∫ x in G, h x ∂μ := by
    apply integral_mono_ae ((V.integrableOn.const_mul c).sub F.integrableOn) H
    filter_upwards [s] with x a
    obtain ⟨y,z,u,w⟩ := a
    change c*v x - f x ≤ h x
    linarith only [w,price x y z u]
  rw [integral_sub (V.integrableOn.const_mul c) F.integrableOn,integral_const_mul] at t
  linarith only [e,t]

theorem coupled_gain (F : Integrable f μ) (V : Integrable v μ)
    (p : ∀ x, 0 ≤ f x) (w : ∀ᵐ x ∂μ, x ∈ P → b ≤ v x) (hb : 0 ≤ b)
    (price : ∀ x y z, samples x y z → c*z ≤ y)
    (t : θ ≤ c) (h : coupled μ P samples f v r c θ) :
    (c-θ)*(r*μ.real P*b) ≤ ∫ x, f x ∂μ := by
  by_contra! a
  let ε := ((c-θ)*(r*μ.real P*b) - ∫ x, f x ∂μ)/2
  obtain ⟨G,g,u,d,j,i,s,e⟩ := h ε (by unfold ε; linarith only [a])
  have k : (∫ _ in G, b ∂μ) ≤ ∫ x in G, v x ∂μ := by
    apply integral_mono_ae (integrable_const _) V.integrableOn
    filter_upwards [ae_restrict_of_ae w,ae_restrict_mem g] with x l y
    exact l (u y)
  rw [setIntegral_const,smul_eq_mul] at k
  have m := (mul_le_mul_of_nonneg_right d hb).trans k
  have q := (mul_le_mul_of_nonneg_left m (sub_nonneg.mpr t)).trans (paired_gain F V price i s e)
  have o := setIntegral_le_integral (s:=G) F (Eventually.of_forall p)
  unfold ε at q
  linarith only [a,o,q]

#print axioms XuGap.MagneticGrid.Recovered.coupled
#print axioms XuGap.MagneticGrid.Recovered.paired_gain
#print axioms XuGap.MagneticGrid.Recovered.coupled_gain

end XuGap.MagneticGrid.Recovered
end
