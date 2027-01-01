import TargetForceContacts.Smear

/-! Rapid decrease in the separation radius for the actual smeared fermion equation, uniformly in all bare couplings. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow

theorem separated_limit {n : ℕ → ℕ+} {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (β : ℕ → ℝ) (hc : IsCutoff c)
    (i : ∀ j, ι j → Component (n j)) (y : ∀ j, ι j → Paper.Lattice (n j))
    (ρ σ t θ η : ∀ j, ι j → Fin 4) (w : ∀ j, ι j → ℂ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (d : ∀ᶠ j in atTop, ∀ l, w j l ≠ 0 → 1 + m j * 2 < separation (y j l) (i j l).1)
    (B : ℝ) (k : ℕ) (hb : ∀ᶠ j in atTop, ∑ l, ‖w j l‖ ≤ B * (m j : ℝ)^k)
    (s : ℕ) :
    Tendsto (fun j => (m j : ℝ)^s *
      ‖expectation (β j) c (smeared (i j) (y j) (ρ j) (σ j) (t j) (θ j) (η j) (w j))‖)
        atTop (𝓝 0) := by
  have r := ((tendsto_pow_const_mul_const_pow_of_lt_one (s+k) rho_pos.le rho_lt).comp hm).mul_const
    (B*256*√3)
  rw [zero_mul] at r
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ r
  filter_upwards [d,hb] with j dj bj
  have h := smeared_bound (i j) (y j) (ρ j) (σ j) (t j) (θ j) (η j) (w j) (β j) hc (m j) dj
  have b := rho_pos
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right bj
    (by positivity))) (by positivity : 0 ≤ (m j : ℝ)^s)).trans ?_
  simp only [Function.comp_apply, pow_add]
  exact le_of_eq (by ring)

end
end TargetForceContacts

#print axioms TargetForceContacts.separated_limit
