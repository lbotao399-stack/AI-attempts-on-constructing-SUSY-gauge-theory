import FrozenIntegral.Line

/-! Integrate over a fixed finite measure. The interior derivative at every translated point follows from the same one-parameter group law. Only the value sections need measurability. -/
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

def Admitted (U : Ω → Config m → ℂ) :
    {n : ℕ} → (Fin n → Link m → Fin 3 → ℝ) → Config m → Prop
  | 0, _, V => Measurable (fun ω => U ω V) ∧ ∃ b : ℝ, ∀ ω, ‖U ω V‖ ≤ b
  | _+1, H, V =>
    (∃ b : ℝ, ∀ᶠ s in 𝓝 (0:ℝ), ∀ ω,
      regular 1 (U ω) H (turn 1 (H 0) s V) ∧
        ‖successive 1 (U ω) H (turn 1 (H 0) s V)‖ ≤ b) ∧
    ∀ᶠ s in 𝓝 (0:ℝ), Admitted U (Fin.tail H) (turn 1 (H 0) s V)

def mean (ν : Measure Ω) (U : Ω → Config m → ℂ) (Z : Config m) :=
  ∫ ω, U ω Z ∂ν

def Exchange (ν : Measure Ω) (U : Ω → Config m → ℂ) (h : Fin n → Link m → Fin 3 → ℝ)
    (V : Config m) : Prop :=
  Measurable (fun ω => successive 1 (U ω) h V) ∧
  Integrable (fun ω => successive 1 (U ω) h V) ν ∧
  regular 1 (mean ν U) h V ∧
  successive 1 (mean ν U) h V = ∫ ω, successive 1 (U ω) h V ∂ν

variable (ν) [IsFiniteMeasure ν]

theorem exchange (a : Admitted U h V) : Exchange ν U h V := by
  induction n generalizing V with
  | zero =>
    rw [Admitted] at a
    obtain ⟨m₀,b,hb⟩ := a
    simp only [Exchange,successive,regular]
    exact ⟨m₀,(integrable_const b).mono' m₀.aestronglyMeasurable (Eventually.of_forall hb),
      trivial,rfl⟩
  | succ n ih =>
    rw [Admitted] at a
    obtain ⟨⟨b,ctrl⟩,v⟩ := a
    have r := v.mono (fun _ e => ih e)
    let f := fun (s : ℝ) ω => successive 1 (U ω) (Fin.tail h) (turn 1 (h 0) s V)
    let j := fun (s : ℝ) ω => successive 1 (U ω) h (turn 1 (h 0) s V)
    have m₀ : Measurable (j 0) :=
      measured_derivative (g:=f) (r.mono fun _ k => k.1)
        (fun ω => line (ctrl.self_of_nhds ω).1)
    obtain ⟨i,d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=f) (F':=j) (bound:=fun _ => b) ctrl
      (r.mono fun _ k => k.1.aestronglyMeasurable) r.self_of_nhds.2.1
      m₀.aestronglyMeasurable (Eventually.of_forall fun ω _ e => (e ω).2)
      (integrable_const b) (Eventually.of_forall fun ω _ e => line (e ω).1)
    have z := d.congr_of_eventuallyEq
      (f₁ := fun s => successive 1 (mean ν U) (Fin.tail h) (turn 1 (h 0) s V))
      (r.mono fun _ k => k.2.2.2)
    simp only [j,turn_origin] at m₀ i z
    refine ⟨m₀,i,?_,?_⟩
    · rw [regular]
      exact ⟨z.differentiableAt,r.mono fun _ k => k.2.2.1⟩
    · rw [successive]
      exact z.deriv

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.Admitted
#print axioms XuGap.FrozenIntegral.mean
#print axioms XuGap.FrozenIntegral.Exchange
#print axioms XuGap.FrozenIntegral.exchange
