import LocalBounds.Common

/-!
# Uniqueness of spectral cuts on the same physical domain

Even a candidate low-energy subspace given only in weak form belongs
to the physical smooth domain. Test its weak energy identity against
vectors truncated by the physical cuts and iterate the resulting
bounded identity. No identification of the two domains is assumed.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
open Continuum (Sector)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {d : ℝ}

private theorem fixed_of_both {A : Module.End ℂ D} {P Q : ℝ → H →L[ℂ] H}
    (r : EnergyCut A P) (u : EnergyCut A Q) (hd : 0 ≤ d) (x : H) :
    Q d (P d x) = P d x :=
  u.of_powers hd (ψ := r.core hd x) ‖r.core hd x‖
    (fun n => (r.low_powers hd (r.core_fixed hd x) n).2)

theorem Compose.cut_unique {A : Module.End ℂ D} {P Q : ℝ → H →L[ℂ] H}
    (r : EnergyCut A P) (u : EnergyCut A Q) (hd : 0 ≤ d) : P d = Q d := by
  ext x
  apply ext_inner_right ℂ
  intro y
  calc
    _ = ⟪Q d (P d x),y⟫_ℂ := by rw [fixed_of_both r u hd]
    _ = ⟪x,P d (Q d y)⟫_ℂ := by rw [u.hermitian d hd,r.hermitian d hd]
    _ = _ := by rw [fixed_of_both u r hd,u.hermitian d hd]

theorem Compose.strong_product {Q : ℕ → H →L[ℂ] H} {v : ℕ → H} {x : H}
    (bound : ∀ n, ‖Q n‖ ≤ 1) (exhaust : ∀ y, Tendsto (fun n => Q n y) atTop (𝓝 y))
    (lim : Tendsto v atTop (𝓝 x)) : Tendsto (fun n => Q n (v n)) atTop (𝓝 x) := by
  have h : Tendsto (fun n => Q n (v n - x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_iff_norm_sub_tendsto_zero.mp lim)
    intro n
    simpa only [one_mul] using (Q n).le_of_opNorm_le (bound n) (v n - x)
  simpa only [map_sub,sub_add_cancel,zero_add] using h.add (exhaust x)

variable [CompleteSpace H]

theorem Compose.weak_fixed (s : Sector D) (hd : 0 ≤ d) (P B : H →L[ℂ] H)
    (bound : ‖B‖ ≤ d) (stable : P * B = B)
    (weak : ∀ x, P x = x → ∀ v : D, ⟪B x,(v:H)⟫_ℂ = ⟪x,(s.energy v:H)⟫_ℂ)
    (x : H) (hx : P x = x) : s.P d x = x := by
  have step (n : ℕ) (y : H) (hy : P y = y) :
      s.energy (s.cut.core (Nat.cast_nonneg n) y) = s.cut.core (Nat.cast_nonneg n) (B y) := by
    apply Subtype.ext
    apply s.dense.eq_of_inner_left
    intro v
    change ⟪(s.energy (s.cut.core (Nat.cast_nonneg n) y) : H),(v:H)⟫_ℂ =
      ⟪s.P n (B y),(v:H)⟫_ℂ
    refine (s.symmetry (s.cut.core (Nat.cast_nonneg n) y) v).trans ?_
    change ⟪s.P n y,(s.energy v:H)⟫_ℂ = _
    rw [s.cut.hermitian n (Nat.cast_nonneg _),s.cut.hermitian n (Nat.cast_nonneg _),
      s.cut.reduce n (Nat.cast_nonneg _)]
    exact (weak y hy (s.cut.core (Nat.cast_nonneg n) v)).symm
  have power (n j : ℕ) (y : H) (hy : P y = y) :
      ‖(s.energy^j) (s.cut.core (Nat.cast_nonneg n) y)‖ ≤ d^j * ‖y‖ := by
    induction j generalizing y with
    | zero =>
      rw [pow_zero,pow_zero,Module.End.one_apply]
      exact (s.P n).le_of_opNorm_le (s.cut.contract n (Nat.cast_nonneg _)) y
    | succ j ih =>
      rw [pow_succ,pow_succ,Module.End.mul_apply,step n y hy,mul_assoc]
      exact (ih (B y) (DFunLike.congr_fun stable y)).trans
        (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le bound y) (pow_nonneg hd _))
  refine tendsto_nhds_unique (((s.P d).continuous.tendsto x).comp (s.exhaust x)) ?_
  refine (s.exhaust x).congr' (Eventually.of_forall fun n => ?_)
  exact (s.cut.of_powers hd (ψ := s.cut.core (Nat.cast_nonneg n) x) ‖x‖
    (fun j => power n j x hx)).symm

#print axioms XuGap.Compose.cut_unique
#print axioms XuGap.Compose.strong_product
#print axioms XuGap.Compose.weak_fixed
end XuGap
