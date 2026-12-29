import XuGap.OriginalU05EnergyNegativeUniform851
open Filter Topology MeasureTheory
namespace XuGap.NativeSchwartz
noncomputable section
theorem originalU05BoundedDeficitSign851 {A : Type}
    (good : Set A) (H m a : ℕ → ℕ → A → ℝ)
    (hcompact : ∀ K : ℝ, ∀ (n l : ℕ → ℕ) (x : ℕ → A),
      StrictMono n → (∀ j, x j ∈ good ∧ H (n j) (l j) (x j) ≤ K) →
      ∃ (s : ℕ → ℕ) (m₀ a₀ : ℝ), StrictMono s ∧ m₀ ≤ 0 ∧ 0 < a₀ ∧
        Tendsto (fun j => m (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 m₀) ∧
        Tendsto (fun j => a (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 a₀))
    (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (atTop : Filter ℕ), ∀ l x,
      x ∈ good → H i l x ≤ K → max (m i l x / a i l x) 0 ≤ ε := by
  by_contra! hn
  have hf : ∃ᶠ i in atTop, ∃ l x, x ∈ good ∧ H i l x ≤ K ∧ ε < max (m i l x / a i l x) 0 := by
    change ¬∀ᶠ i in atTop, ¬∃ l x, x ∈ good ∧ H i l x ≤ K ∧ ε < max (m i l x / a i l x) 0
    simpa only [not_exists,not_and,not_lt] using hn
  obtain ⟨n,hn,hbad⟩ := extraction_of_frequently_atTop hf
  choose l x hx using hbad
  obtain ⟨s,m₀,a₀,hs,hm₀,ha₀,hm,ha⟩ := hcompact K n l x hn (fun j => ⟨(hx j).1,(hx j).2.1⟩)
  have hr := hm.div ha ha₀.ne'
  have ht : Tendsto (fun j => max (m (n (s j)) (l (s j)) (x (s j)) / a (n (s j)) (l (s j)) (x (s j))) 0) atTop (𝓝 0) := by
    have hh : max (m₀/a₀) 0 = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg hm₀ ha₀.le)
    simpa only [hh] using hr.max (tendsto_const_nhds (x := (0 : ℝ)))
  obtain ⟨j,hj⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
  exact not_lt_of_ge hj.le ((hx (s j)).2.2)

theorem originalU05BoundedDeficitSign_ae851 {A : Type} [MeasurableSpace A] (μ : Measure A)
    (good : Set A) (hgood : ∀ᵐ x ∂μ, x ∈ good) (H m a : ℕ → ℕ → A → ℝ)
    (hcompact : ∀ K : ℝ, ∀ (n l : ℕ → ℕ) (x : ℕ → A),
      StrictMono n → (∀ j, x j ∈ good ∧ H (n j) (l j) (x j) ≤ K) →
      ∃ (s : ℕ → ℕ) (m₀ a₀ : ℝ), StrictMono s ∧ m₀ ≤ 0 ∧ 0 < a₀ ∧
        Tendsto (fun j => m (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 m₀) ∧
        Tendsto (fun j => a (n (s j)) (l (s j)) (x (s j))) atTop (𝓝 a₀))
    (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (atTop : Filter ℕ), ∀ l, ∀ᵐ x ∂μ,
      H i l x ≤ K → max (-(-m i l x / a i l x)) 0 ≤ ε := by
  filter_upwards [originalU05BoundedDeficitSign851 good H m a hcompact K ε hε] with i hi
  intro l
  filter_upwards [hgood] with x hx
  simpa [neg_div] using hi l x hx
#print axioms originalU05BoundedDeficitSign851
#print axioms originalU05BoundedDeficitSign_ae851
end
end XuGap.NativeSchwartz
