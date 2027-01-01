import TargetWardResponse.Panel

/-! The weighted centered response decays faster than any fixed power for polynomially priced panels. No size of a fitted list is postulated here. -/

namespace TargetWardResponse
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
open TargetForceContacts

theorem total_decay (β : ℝ) (m : ℕ) (R : ℝ) :
    total β m R ≤ total β 0 R * rate^m := by
  have h := pow_le_pow_left₀ rho_pos.le (show rho ≤ rate by norm_num [rho, rate]) m
  have e := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 24 * |β| * (256 * √3) by positivity)
  unfold total shiftCost
  simp only [pow_zero]
  linarith

theorem panel_limit {n : ℕ → ℕ+} {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (β : ℕ → ℝ) (hc : IsCutoff c)
    (x : ∀ j, ι j → Paper.Lattice (n j)) (α : ∀ j, ι j → Fin 4)
    (y : ∀ j, ι j → Paper.Lattice (n j)) (ρ σ t : ∀ j, ι j → Fin 4)
    (w : ∀ j, ι j → ℂ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (d : ∀ᶠ j in atTop, ∀ l, w j l ≠ 0 → 1 + m j * 2 < separation (y j l) (x j l))
    (B : ℝ) (k : ℕ) (hb : ∀ᶠ j in atTop,
      (∑ l, ‖w j l‖) * total (β j) 0 (rowPrice (n j) (β j) c) ≤ B * (m j : ℝ)^k)
    (s : ℕ) :
    Tendsto (fun j => (m j : ℝ)^s *
      ‖expectation (β j) c (panel (x j) (α j) (y j) (ρ j) (σ j) (t j) (w j) (β j) hc)‖)
        atTop (𝓝 0) := by
  have r := ((tendsto_pow_const_mul_const_pow_of_lt_one (s+k) rate_pos.le rate_lt).comp hm).mul_const B
  rw [zero_mul] at r
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ r
  filter_upwards [d,hb] with j dj bj
  have h := panel_bound (x j) (α j) (y j) (ρ j) (σ j) (t j) (w j) (β j) hc (m j) dj
  have u := h.trans (mul_le_mul_of_nonneg_left (total_decay _ _ _) (by positivity))
  rw [← mul_assoc] at u
  have g := u.trans (mul_le_mul_of_nonneg_right bj (pow_nonneg rate_pos.le _))
  refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (m j : ℝ)^s)).trans ?_
  simp only [Function.comp_apply, pow_add]
  exact le_of_eq (by ring)

end
end TargetWardResponse

#print axioms TargetWardResponse.total_decay
#print axioms TargetWardResponse.panel_limit
