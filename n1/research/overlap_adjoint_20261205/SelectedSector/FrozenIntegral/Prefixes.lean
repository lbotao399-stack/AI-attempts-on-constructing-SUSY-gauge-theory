import FrozenIntegral.Exchange

/-! At each earlier link use an interval before varying the next one. Fixed output flags can restrict the available extensions. No uniform radius in the volume is needed. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (turn regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U : Ω → Config m → ℂ}

def Along (P : ∀ k : ℕ, (Fin k → Link m → Fin 3 → ℝ) → Config m → Prop) :
    {n : ℕ} → (Fin n → Link m → Fin 3 → ℝ) → Config m → Prop
  | 0, H, Z => P 0 H Z
  | k+1, H, Z => ∀ᶠ s in 𝓝 (0:ℝ), let z := turn 1 (H 0) s Z
      P (k+1) H z ∧ Along P (Fin.tail H) z

variable {P T : ∀ k : ℕ, (Fin k → Link m → Fin 3 → ℝ) → Config m → Prop}

theorem base (a : Along P h V) : P n h V := by
  cases n with
  | zero => exact a
  | succ n =>
    rw [Along] at a
    simpa only [turn_origin] using a.self_of_nhds.1

theorem restrict (a : Along P h V) (step : ∀ k H Z, P k H Z → T k H Z) : Along T h V := by
  induction n generalizing V with
  | zero => exact step _ _ _ a
  | succ n ih =>
    rw [Along] at a ⊢
    filter_upwards [a] with s e
    exact ⟨step _ _ _ e.1,ih e.2⟩

theorem neighborhood (a : ∀ᶠ Z in 𝓝 V, ∀ k ≤ n, ∀ H, P k H Z) : Along P h V := by
  induction n generalizing V with
  | zero => exact a.self_of_nhds 0 le_rfl h
  | succ n ih =>
    rw [Along]
    filter_upwards [(turn_tendsto (h 0) V).eventually
      (eventually_eventually_nhds.mpr a)] with s e
    exact ⟨e.self_of_nhds _ le_rfl h,ih (e.mono fun _ k j h' => k j (by omega))⟩

theorem admit_of_along (a : Along P h V) (b : ℕ → ℝ)
    (m₀ : ∀ h : Fin 0 → Link m → Fin 3 → ℝ, ∀ Z, P 0 h Z → Measurable (fun ω => U ω Z))
    (v : ∀ k H Z, P k H Z → ∀ ω,
      regular 1 (U ω) H Z ∧ ‖successive 1 (U ω) H Z‖ ≤ b k) :
    Admitted U h V := by
  induction n generalizing V with
  | zero =>
    rw [Admitted]
    exact ⟨m₀ _ _ a,b 0,fun ω => (v 0 h V a ω).2⟩
  | succ n ih =>
    rw [Along] at a
    rw [Admitted]
    exact ⟨⟨b _,a.mono fun _ e => v _ _ _ e.1⟩,a.mono fun _ e => ih e.2⟩

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.Along
#print axioms XuGap.FrozenIntegral.base
#print axioms XuGap.FrozenIntegral.restrict
#print axioms XuGap.FrozenIntegral.neighborhood
#print axioms XuGap.FrozenIntegral.admit_of_along
