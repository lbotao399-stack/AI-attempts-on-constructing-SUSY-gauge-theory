import TargetMassCoefficients.Finite

/-! A measured bound with the original field block and both torus indices unchanged. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix TargetCenteredSusceptibility
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
variable {N : ℕ+}
open DoubledMassNativeIntegrability
variable {c : SU2 → ℝ}

variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}

theorem on_array (A : TargetReconstruction.OneArray c p n b e)
    (i j : ℕ) (hc : IsCutoff c) (s : OnSupport (n i j) c)
    (hp : 0 < p i) (r : Bool → ℂ)
    (hr : ∀ v, ∑ u, r u * A.Z i j (.bilinear u) (.bilinear v) = 1)
    {T : ℝ} (hT : ∀ u v, ‖fitted A i j u v‖ ≤ T)
    (l : Paper.Lattice (n i j) × Fin 4) (a : Fin 3) (k : Component (n i j))
    (f : GaugeField (n i j * 2) → Component (n i j) → ℂ)
    (hf : ∀ w, ContinuousOn (fun U => f U w) {U | Regular (fermionLinks U)})
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ U, wilsonWeight (b i j) c U ≠ 0 →
      ∑ w, ‖follow l a f U w‖ ^ 2 ≤ B ^ 2) :
    ‖expectation (b i j) c (oneRemoved l a k f)‖ ≤
      2 * B * √(3 * (Fintype.card (Paper.Lattice (n i j)) : ℝ) +
        ((∑ u, ‖r u‖)^2 * T) / (8 * (p i / n i j : ℝ)^8)) := by
  refine (deletion l a (b i j) hc s k f hf hB h).2.2.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (array_bound A hc i j s hp r hr hT))
    (by positivity)

theorem from_one_mass (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (l : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
    (b : GaugeField (N * 2) → Component N → ℂ)
    (hb : ∀ w, ContinuousOn (fun U => b U w) {U | Regular (fermionLinks U)})
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ U, wilsonWeight β c U ≠ 0 →
      ∑ k, ‖follow l a b U k‖ ^ 2 ≤ B ^ 2) {t : ℝ} (ht : 0 < t) :
    ‖expectation β c (oneRemoved l a i b)‖ ≤
      2 * B * √(‖actualCenterPartition N β c t‖ - 1) / t := by
  refine (deletion l a β hc s i b hb hB h).2.2.trans ?_
  have g := Real.sqrt_le_sqrt (susceptibility N β hc ht).2
  rw [Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le] at g
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g (by positivity)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.on_array
#print axioms TargetMassCoefficients.from_one_mass
