import LocalAction

/-! In the target conventions the common kernel of both chiralities
lies in the vacuum line. No spectral gap is needed. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

private theorem sigma_detects (b : Fin 4 → ℂ)
    (h : ∀ α β, 2 * ∑ μ, sigma μ α β * b μ = 0) : ∀ μ, b μ = 0 := by
  have h₀ : sigma 0 = !![0,1;1,0] := rfl
  have h₁ : sigma 1 = !![0,-Complex.I;Complex.I,0] := rfl
  have h₂ : sigma 2 = !![1,0;0,-1] := rfl
  have h₃ : sigma 3 = 1 := rfl
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp [Fin.sum_univ_four,h₀,h₁,h₂,h₃] at h00 h01 h10 h11
  have ha : b 0 = 0 := by
    have H : 2 * b 0 = 0 := by
      rw [two_mul]
      calc
        _ = (b 0 + -(Complex.I * b 1)) + (b 0 + Complex.I * b 1) := by abel
        _ = 0 := by rw [h01,h10,add_zero]
    exact (mul_eq_zero.mp H).resolve_left (by norm_num)
  have hb : b 1 = 0 := by simpa [ha] using h10
  have hd : b 3 = 0 := by
    have H : 2 * b 3 = 0 := by
      rw [two_mul]
      calc
        _ = (b 2 + b 3) + (-b 2 + b 3) := by abel
        _ = 0 := by rw [h00,h11,add_zero]
    exact (mul_eq_zero.mp H).resolve_left (by norm_num)
  have hc : b 2 = 0 := by simpa [hd] using h00
  intro μ
  fin_cases μ
  · exact ha
  · exact hb
  · exact hc
  · exact hd

namespace IsWightman
variable (hw : IsWightman T)
include hw

theorem zero_momentum_invariant (x : T.domain) (hp : ∀ μ, T.momentum μ x = 0) :
    ∀ a : Space, T.poincare a 1 x = (x:T.H) := by
  have haxis (μ : Fin 4) (s : ℝ) :
      T.poincare (s • EuclideanSpace.single μ 1) 1 x = (x:T.H) := by
    let F := fun r : ℝ => -Complex.I • T.poincare (r • EuclideanSpace.single μ 1) 1 x
    have h0 (t : ℝ) : HasDerivAt F 0 t := by
      have he : hw.momentumMap μ x = 0 := hp μ
      have hd := hw.trajectory_deriv μ x t
      rw [hw.translate_momentum,he,map_zero] at hd
      exact hd
    have he := is_const_of_deriv_eq_zero (f:=F) (fun t => (h0 t).differentiableAt)
      (fun t => (h0 t).deriv) s 0
    unfold F at he
    rw [zero_smul,hw.poincare_one] at he
    have hz := sub_eq_zero.mpr he
    rw [← smul_sub] at hz
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  intro a
  have hsum : (∑ μ, a μ • EuclideanSpace.single μ (1:ℝ)) = a := by
    simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr a
  suffices he : ∀ s : Finset (Fin 4),
      T.poincare (∑ μ ∈ s, a μ • EuclideanSpace.single μ 1) 1 x = (x:T.H) by
    simpa only [hsum] using he Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,hw.poincare_one]; rfl
  | @insert μ s hμ ih =>
    rw [Finset.sum_insert hμ,hw.translation_add,ih,haxis]

theorem charge_kernel_vacuum {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    (hm : ∀ α β (ψ χ : T.domain), ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ)
    (x : T.domain) (hx : ∀ α, Q α x = 0 ∧ Qstar α x = 0) :
    ∃ c : ℂ, (x:T.H) = c • T.vacuum := by
  apply hw.vacuum_unique
  apply hw.zero_momentum_invariant
  intro μ
  apply hw.dense_domain.eq_of_inner_right ℂ
  intro v hv
  rw [inner_zero_right]
  refine sigma_detects (fun ν => ⟪v,T.momentum ν x⟫_ℂ) (fun α β => ?_) μ
  exact (hm α β ⟨v,hv⟩ x).symm.trans (by rw [(hx β).2,(hx α).1]; simp)

end IsWightman
end
end Paper
