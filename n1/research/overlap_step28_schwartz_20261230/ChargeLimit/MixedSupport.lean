import ChargeLimit.PauliRegion
import ChargeLimit.WeylForms

/-! From the diagonal mixed charge bracket to the full multiplier
spectrum condition. No Lorentz action, spectral calculus for
unbounded operators, or extension of charges to smooth vectors. -/
noncomputable section
open Paper Filter MeasureTheory Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral
open Physical.Frames
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma expand_spin (u : Fin 2 → ℂ) (a : Fin 4 → ℂ) :
    contract (star u) u (Matrix.of fun i j => 2 * ∑ μ, sigma μ i j * a μ) =
      2 * ∑ μ, spin u μ * a μ := by
  simp only [contract,Pi.star_apply,Matrix.of_apply,spin,Finset.mul_sum,Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext i
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma spin_nonnegative (S Q : Fin 2 → H) {a : Fin 4 → ℂ}
    (h : ∀ i j, ⟪S i,S j⟫_ℂ + ⟪Q j,Q i⟫_ℂ = 2 * ∑ μ, sigma μ i j * a μ)
    (u : Fin 2 → ℂ) : 0 ≤ (∑ μ, spin u μ * a μ).re := by
  have he := contract_forms S S Q Q (star u) u
  simp only [Pi.star_apply,star_star,h,expand_spin] at he
  have hk := congrArg Complex.re he
  rw [two_mul,add_re,add_re] at hk
  have hn (w : H) : 0 ≤ (⟪w,w⟫_ℂ).re :=
    (sq_nonneg ‖w‖).trans_eq (inner_self_eq_norm_sq (𝕜:=ℂ) w).symm
  linarith only [hk,hn (∑ i, u i • S i),hn (∑ j, star (u j) • Q j)]

namespace Rep.Core
variable [CompleteSpace H] {R : Rep H} {D : Submodule ℂ H} (C : R.Core D)

def Bracket : Prop :=
  ∀ v : D, ∃ S Q : Fin 2 → H, ∀ i j,
    ⟪S i,S j⟫_ℂ + ⟪Q j,Q i⟫_ℂ = 2 * ∑ μ, sigma μ i j * ⟪(v:H),C.P μ v⟫_ℂ

omit [CompleteSpace H] in
theorem spin_positive (hb : C.Bracket) (u : Fin 2 → ℂ) : C.Nonnegative (spin u) := by
  intro v
  obtain ⟨S,Q,h⟩ := hb v
  simp only [combine_apply,inner_sum,inner_smul_right]
  exact spin_nonnegative S Q (a:=fun μ => ⟪(v:H),C.P μ v⟫_ℂ) h u

theorem spectral (hb : C.Bracket) (f : Test)
    (h : ∀ p : Fin 4 → ℝ, 0 ≤ p 3 → 0 ≤ lorentzForm p p →
      ∫ x : X, exp (I * lorentzForm p x) * f x = 0)
    (v : H) : (∫ x : X, f x • R.U x v) = 0 := by
  apply C.support f _ v
  intro p hp
  obtain ⟨ht,hc⟩ := cone p (fun u => hp _ (C.spin_positive hb u))
  exact h p ht hc

end Rep.Core
end ChargeLimit.Spectral
