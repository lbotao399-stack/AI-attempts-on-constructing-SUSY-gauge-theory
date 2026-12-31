import ChargeLimit.ForceCoarse

/-! Any number of actual bad coarse or fine plaquettes costs extensive
Wilson energy. Each set consists of distinct faces of the physical lattice. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

open Haar (Square)
variable {s : Square N} {V : GaugeField N} {U : GaugeField (N*2)}

def hard (B : Finset (Square N)) (V : GaugeField N) (δ : ℝ) :=
  ∀ s ∈ B, δ ≤ coarse V s

theorem coarse_flags (B : Finset (Square N)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : hard B (fermionLinks U) δ) :
    B.card * δ^2/8 ≤ action U := by
  have l : ∑ _s ∈ B, δ^2 ≤ ∑ s ∈ B, (coarse (fermionLinks U) s)^2 :=
    Finset.sum_le_sum fun s hs => pow_le_pow_left₀ hδ (h s hs) 2
  rw [Finset.sum_const,nsmul_eq_mul] at l
  linarith only [l,action_lower U B]

theorem fine_flags (B : Finset (Face N)) (hs : B ⊆ faces N) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ B, δ ≤ chord (loop p U)) :
    B.card * δ^2/2 ≤ action U := by
  have l : ∑ _s ∈ B, δ^2 ≤ ∑ p ∈ B, chord (loop p U)^2 :=
    Finset.sum_le_sum fun p hp => pow_le_pow_left₀ hδ (h p hp) 2
  simp only [Finset.sum_const,nsmul_eq_mul,← energy_eq,← Finset.mul_sum] at l
  have k : ∑ p ∈ B, energy (loop p U) ≤ action U :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => energy_nonneg _)
  linarith only [l,k]

end ChargeLimit.Force
