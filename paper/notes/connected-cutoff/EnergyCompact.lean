import EnergySign
import EnergyRatioLimit

/-! # The transfer sign on subsequential limits removes the uniform sign hypothesis -/
namespace Paper
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem energy_negative_compact {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (e D : ℕ → ℕ → X → ℝ) (good : ℕ → ℕ → X → Prop)
    (hg : ∀ i l, ∀ᵐ x ∂μ, good i l x)
    (hc : ∀ B : ℝ, ∀ ψ l : ℕ → ℕ, StrictMono ψ → ∀ x : ℕ → X,
      (∀ i, good (ψ i) (l i) (x i)) → (∀ i, D (ψ i) (l i) (x i) ≤ B) →
      ∃ (φ : ℕ → ℕ) (E : ℝ), StrictMono φ ∧ 0 ≤ E ∧
        Tendsto (fun j => e (ψ (φ j)) (l (φ j)) (x (φ j))) atTop (𝓝 E)) :
    ∀ B ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l, ∀ᵐ x ∂μ, D i l x ≤ B → -e i l x ≤ ε := by
  intro B ε hε
  by_contra hn
  obtain ⟨ψ,hψ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hbad (i : ℕ) :
      ∃ l x, good (ψ i) l x ∧ D (ψ i) l x ≤ B ∧ ε < -e (ψ i) l x := by
    by_contra h
    apply hh i
    intro l
    filter_upwards [hg (ψ i) l] with x hx
    exact fun hd => le_of_not_gt fun he => h ⟨l,x,hx,hd,he⟩
  choose l x h using hbad
  obtain ⟨φ,E,_,hE,ht⟩ := hc B ψ l hψ x (fun i => (h i).1) (fun i => (h i).2.1)
  have hz : ε ≤ -E := ge_of_tendsto ht.neg (Eventually.of_forall fun i => (h (φ i)).2.2.le)
  linarith

theorem energy_slab_compact {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (e D : ℕ → ℕ → X → ℝ) (good : ℕ → ℕ → X → Prop)
    (hg : ∀ i l, ∀ᵐ x ∂μ, good i l x)
    (hc : ∀ B : ℝ, ∀ ψ l : ℕ → ℕ, StrictMono ψ → ∀ x : ℕ → X,
      (∀ i, good (ψ i) (l i) (x i)) → (∀ i, D (ψ i) (l i) (x i) ≤ B) →
      ∃ (φ : ℕ → ℕ) (E a t C : ℝ) (A G h : ℝ → ℝ → ℝ),
        StrictMono φ ∧ Tendsto (fun j => e (ψ (φ j)) (l (φ j)) (x (φ j))) atTop (𝓝 E) ∧
        0 < a ∧ 1 ≤ t ∧ 0 ≤ C ∧ ∀ᶠ R in atTop,
          0 ≤ A R t ∧ (∀ s ∈ Icc 1 t, G R s ≤ 0) ∧
          IntervalIntegrable (G R) volume 1 t ∧ IntervalIntegrable (h R) volume 0 1 ∧
          (∀ s ∈ Ioc (0:ℝ) 1, h R s ≤ C / R^2 * s ^ (-13/4:ℝ)) ∧
          (∀ s ∈ Ioc (0:ℝ) 1, |h R s - h R 0| ≤ C * R^2 * s^2) ∧
          |2 * A R t - 2*a*E - 2 * (∫ s in (0:ℝ)..1, h R s) -
            2 * (∫ s in (1:ℝ)..t, G R s)| ≤ C/R^2) :
    ∀ B ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l, ∀ᵐ x ∂μ, D i l x ≤ B → -e i l x ≤ ε := by
  apply energy_negative_compact μ e D good hg
  intro B ψ l hψ x hx hD
  obtain ⟨φ,E,a,t,C,A,G,h,hφ,ht,ha,h1,hC,hs⟩ := hc B ψ l hψ x hx hD
  exact ⟨φ,E,hφ,ward_energy_sign ha h1 hC A G h hs,ht⟩

end
end Paper
