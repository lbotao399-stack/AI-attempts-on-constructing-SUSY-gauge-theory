import TargetProductReadings.PhysicalReads
import Paper.Step11

/-! Centering of actual target bilinears on the periods and cutoffs singled out by Step 11. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

def CenteredAt (N : ℕ+) (c : SU2 → ℝ) : Prop :=
  ∀ β : ℝ, ∀ (x : Lattice N) (u : Bool),
    expectation (N := N) β c (fun U => latticeField x U (.bilinear u)) = 0

def Centering (B : ℕ+) (c : SU2 → ℝ) : Prop :=
  IsCutoff c ∧ ∀ N : ℕ+, (∃ M : ℕ+, N = M*2*B) → CenteredAt N c

open scoped Matrix.Norms.L2Operator

theorem centering_threshold :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ c : SU2 → ℝ,
      IsCutoff c → (∀ g, c g ≠ 0 → ‖g.val - 1‖ ≤ ε) → Centering B c := by
  obtain ⟨B₀,h⟩ := Paper.step11
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,hε,_,H⟩ := h B hB
  refine ⟨ε,hε,fun c hc hsmall => ⟨hc,fun N hN β x u => ?_⟩⟩
  rw [expectation,H N hN β c hc hsmall x u,zero_div]

theorem mixed_centered (r : Regulator) (hc : IsCutoff c) (h : CenteredAt r.size c)
    (x : Lattice r.size) (u : Bool) :
    expectation (N := r.size) r.beta c (marked r.Z (.bilinear u) x) = 0 := by
  rw [show marked r.Z (.bilinear u) x = (fun U => ∑ m, r.Z (.bilinear u) m • latticeField x U m)
    from rfl,weighted_expectation r.beta hc (r.Z (.bilinear u)) (fun m U => latticeField x U m)
    (fun m => tame_field x m)]
  apply Finset.sum_eq_zero
  intro m _
  cases m with
  | bilinear v => rw [h r.beta x v,mul_zero]
  | strength ρ σ α =>
    rw [r.blocks _ _ (by simp [Paper.Field.fermionic]),zero_mul]

theorem smeared_centered (r : Regulator) (hc : IsCutoff c) (h : CenteredAt r.size c)
    (u : Bool) (f : Space → ℂ) :
    expectation (N := r.size) r.beta c (smear r.mesh r.Z (.bilinear u) f) = 0 := by
  change expectation (N := r.size) r.beta c (fun U => ∑ x : Lattice r.size,
    ((r.mesh:ℂ)^4 * f (position r.mesh x)) • marked r.Z (.bilinear u) x U) = 0
  rw [weighted_expectation r.beta hc (fun x => (r.mesh:ℂ)^4 * f (position r.mesh x))
    (marked r.Z (.bilinear u)) (tame_marked r.Z (.bilinear u))]
  exact Finset.sum_eq_zero (fun x _ => by rw [mixed_centered r hc h,mul_zero])

end
end TargetReconstruction.UniformOrder
