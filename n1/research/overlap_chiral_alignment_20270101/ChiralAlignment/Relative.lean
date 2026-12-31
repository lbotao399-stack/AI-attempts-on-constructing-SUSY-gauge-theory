import ChiralAlignment.Bounded

/-! Uniform homogeneous leakage bound in the free coordinates. The scale is the norm of the vector being tested. -/

noncomputable section

open Filter Topology Set Function
open Complex GoT GoT.Theory LatticeDag.RingSplit
namespace ChiralAlignment

variable {T : Theory} {M : Free} {F : Frame M T} {N : ℕ}

theorem relative (f : F.Free3) (α : Fin 2) (L : M.X (N+1) →ₗ[ℂ] ℂ)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ V : T.dim N, T.δb α V = 0 →
      ‖L (M.δb N α (F.J N i V))‖ ≤ ε * ‖F.J N i V‖ := by
  filter_upwards [bounded f α L 1 p] with i h
  intro v c
  by_cases h0 : F.J N i v = 0
  · rw [h0,map_zero,map_zero,norm_zero,norm_zero,mul_zero]
  have a := norm_pos_iff.mpr h0
  let t := ((‖F.J N i v‖ : ℝ) : ℂ)⁻¹
  have n : ‖t‖ = ‖F.J N i v‖⁻¹ := by simp [t]
  have unit : ‖F.J N i (t • v)‖ ≤ 1 := by
    rw [map_smul,norm_smul,n,inv_mul_cancel₀ a.ne']
  have s := h (t • v) (by rw [Submodule.coe_smul,map_smul,c,smul_zero]) unit
  rw [map_smul,map_smul,map_smul,norm_smul,n,inv_mul_lt_iff₀ a,mul_comm] at s
  exact s.le

def Seen (F : Frame M T) (α : Fin 2) (L : M.X (N+1) →ₗ[ℂ] ℂ) (v : T.dim N) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, ε * ‖F.J N i v‖ < ‖L (M.δb N α (F.J N i v))‖

theorem not_closed (f : F.Free3) {α : Fin 2} {L : M.X (N+1) →ₗ[ℂ] ℂ} {v : T.dim N}
    (h : Seen F α L v) : T.δb α v ≠ 0 := by
  obtain ⟨ε,p,h⟩ := h
  intro z
  exact h (by filter_upwards [relative f α L p] with i b using not_lt_of_ge (b v z))

end ChiralAlignment

#print axioms ChiralAlignment.relative
#print axioms ChiralAlignment.not_closed
