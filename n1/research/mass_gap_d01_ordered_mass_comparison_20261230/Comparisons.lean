import OrderedMass.Amplitude
import OrderedMass.Regular

/-! Uniform comparison through the actual polynomial reading on a pair of finite lattice words. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]
open Metric
variable {R : ℝ} {A B : ℂ → Config n → Obs n}
variable {U V : Config n → Obs n} {β b α : ℝ}

def Payment (R α : ℝ) (χ p q : ℂ → ℂ) : Prop :=
  DiffContOnCl ℂ χ (ball 0 R) ∧ χ 0 * q 0 = 1 ∧
    ((R = 2 ∧ angular R (departure χ q) ≤ 1 / 2 ∧ angular R (defect χ p q) ≤ α) ∨
     (2 ≤ R ∧ 4 * angular R (weighted χ q) ≤ R ∧ 2 * (angular R (defect χ p q) / R) ≤ α))

theorem circle_test {χ p q : ℂ → ℂ} (h : Payment R α χ p q)
    (hp : DiffContOnCl ℂ p (ball 0 R)) (hq : DiffContOnCl ℂ q (ball 0 R)) :
    CircleTest α p q := by
  rcases h with ⟨hχ,h0,⟨rfl,hv,ha⟩|⟨hR,hv,ha⟩⟩
  · exact Or.inl ⟨χ,short_of_averages hχ hp hq h0 hv ha⟩
  · exact Or.inr ⟨χ,R,_,_,envelope_of_averages hχ hp hq h0 le_rfl le_rfl,hR,hv,ha⟩

def Control (β b α : ℝ) (U V : Config n → Obs n) : Prop :=
  ∃ R A χ, A ∈ mix n R ∧ A 0 = U ∧ A 1 = V ∧
    Payment R α χ (amplitude β b A) (empty n β b)

theorem controlled (h : Control β b α U V) :
    ‖expect β b V - expect β 0 U‖ ≤ 2 * α := by
  obtain ⟨R,A,χ,hA,rfl,rfl,h⟩ := h
  have hv := normalized_real β b hA 1
  have hu := normalized_real β b hA 0
  simp only [Complex.ofReal_one, one_mul] at hv
  simp only [Complex.ofReal_zero, zero_mul] at hu
  rw [← hv, ← hu]
  exact (circle_test h (amplitude_regular β b hA) (empty_regular n β b)).step

theorem good_endpoints (h : Control β b α U V) : U ∈ Good n ∧ V ∈ Good n := by
  obtain ⟨R,A,χ,hA,rfl,rfl,_⟩ := h
  exact ⟨mixed_good hA 0, mixed_good hA 1⟩

#print axioms OrderedMass.Payment
#print axioms OrderedMass.circle_test
#print axioms OrderedMass.Control
#print axioms OrderedMass.controlled
#print axioms OrderedMass.good_endpoints

end OrderedMass
end
