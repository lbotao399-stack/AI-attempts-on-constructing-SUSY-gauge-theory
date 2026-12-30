import ParityRank.Receiver
import ParityRank.Rates

/-! The lost mass for the actual readings is at most the rank bound plus the comparison exception. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]
  {β m u v j : ℝ} {h r : ℕ} {μ : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {D : Ω → Draw n α h}
variable {γ : Type} [Fintype γ] [DecidableEq γ] {τ c z g : ℝ}
  {W A : Ω → Matrix γ (Slot n) ℂ} {L R : Ω → Matrix α γ ℂ} {S B : Set Ω}

def failures (D : Ω → Draw n α h) (W : Ω → Matrix γ (Slot n) ℂ) (u v : ℝ) (r : ℕ)
    (τ c z : ℝ) : Set Ω :=
  {x | ¬ (‖W x * (D x).mid u v‖ ≤ z ∧ (D x).receives (W x) u v r τ c)}

theorem failure_price (p : Physical D ν β m u v μ)
    (hn : m ≤ 1) (hu : 0 < u) (hb : v ≤ 1/2) (ht : 0 ≤ τ)
    (hd : Fintype.card α * (τ*u⁻¹*(c*z)) ≤ ‖μ‖/2)
    (hS : S = failures D W u v r τ c z) (hm : MeasurableSet S) (hB : MeasurableSet B)
    (hW : ∀ᵐ x ∂ν, x ∉ B →
      ‖L x‖ ≤ c ∧ ‖R x‖ ≤ c ∧ (D x).F = L x * W x ∧ (D x).G = R x * W x ∧
      ‖A x‖ + ‖(W x-A x)*(D x).K m‖ * (m+2*v) ≤ z)
    (h : ∀ T : Set Ω, MeasurableSet T →
      (∀ᵐ x ∂ν, x ∈ T → approximable ((D x).array m u v) r (‖μ‖/2)) → ν.real T ≤ g) :
    ν.real S ≤ g + ν.real B := by
  have inc : S ⊆ S \ B ∪ B := by rw [Set.diff_union_self]; exact Set.subset_union_left
  refine (measureReal_mono inc).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add_right (h _ (hm.diff hB) ?_) _
  filter_upwards [p.support,hW] with x hx hw
  intro hx'
  obtain ⟨hl,hr,hf,hg,ha⟩ := hw hx'.2
  have h' : x ∈ failures D W u v r τ c z := hS ▸ hx'.1
  exact of_not_not fun e => h' ((D x).receive (W x) (A x) (L x) (R x)
    hx p.mass hn hu p.upper.le hb ht hl hr hf hg ha hd e)

#print axioms ParityRank.failures
#print axioms ParityRank.failure_price

end ParityRank
end
