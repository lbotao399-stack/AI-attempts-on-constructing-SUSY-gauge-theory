import FrozenIntegral.Tags

/-! Use a separate physical precision, chart, insertion and window for each full frozen sample. Never average the covariance before inversion. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalWindows (Coordinate)
open OrderedLinks (regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open ObservedIntegral (original uncut Full pull)
open MovingIntegral (jet Limit)
open MovingWindows (restricted)
variable {l m n : ℕ} [NeZero l] [NeZero m] {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {I Γ J Out : Type} [Fintype I] [DecidableEq I] [Fintype Γ] [DecidableEq J] [Fintype Out]
    (loc : I ↪ Coordinate (l*m)) (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    (g : ℝ) (β : ℂ)
    (Y : Ω → Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Ω → Config m → Coordinate (l*m) → ℝ)
    (O : Ω → NativeWindowRoster (Coordinate (l*m)))
    (raw : Ω → Out → Config m → (I → ℝ) → ℂ)
    (S : Ω → Set (I → ℝ)) {p : ℕ → ℝ≥0∞}

def value (ω : Ω) (i : Out) :=
  uncut loc lab g β (Y ω) (a ω) (O ω) (raw ω i)

def measurableAt (Z : Config m) :=
  ∀ i, Measurable (fun z : Ω × (I → ℝ) =>
    original loc lab g β (Y z.1) (a z.1) (O z.1) (raw z.1 i) Z z.2)

def returned (h : Fin n → Link m → Fin 3 → ℝ) (V : Config m) (ω : Ω) (i : Out) :=
  jet (restricted (Y ω) (O ω) loc V)⁻¹ (β*(g:ℂ)^2)
    (pull loc lab links order s g V β (Y ω) (a ω) (O ω) (raw ω i) (S:=S ω)) V h

omit [NeZero l] [NeZero m] [DecidableEq J] [Fintype Out] in
theorem sections (e : measurableAt loc lab g β Y a O raw V) (i : Out) :
    Measurable (fun ω => value loc lab g β Y a O raw ω i V) :=
  (e i).stronglyMeasurable.integral_prod_right'.measurable

theorem fixed {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (e : n = 0 → measurableAt loc lab g β Y a O raw V)
    (f : ∀ ω, Full loc lab links order s g V h β (Y ω) (a ω) (O ω) (S ω) (raw ω) b) :
    point (value loc lab g β Y a O raw) (fun _ => b) n h V := by
  refine ⟨fun h₀ => sections loc lab g β Y a O raw (e h₀),
    fun ω i => ((f ω).2.1 i).1,fun ω => ?_,hb⟩
  unfold values
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact (f ω).2.2.2.1

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.value
#print axioms XuGap.FrozenIntegral.measurableAt
#print axioms XuGap.FrozenIntegral.returned
#print axioms XuGap.FrozenIntegral.sections
#print axioms XuGap.FrozenIntegral.fixed
