import XuGap.CartesianPull

/-!
# Orthogonal invariance at every degree, with a split constant mode
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

variable {d m : ℕ} {f g : AngleTest}

variable (S : Momentum ≃ₗᵢ[ℝ] Momentum)

theorem anglePull_monomial (σ : Fin m → Fin 4) :
    anglePull S (angleMonomial σ) ∈ cartesianSpan m := by
  induction m with
  | zero =>
    simpa [angleMonomial,anglePull_one] using (cartesianSpan_reads 0).one
  | succ m ih =>
    have e : angleMonomial σ = angleMonomial (fun i : Fin m => σ i.succ) * angleCoord (σ 0) := by
      simp only [angleMonomial,Fin.prod_univ_succ,mul_comm]
    rw [e,anglePull_mul,anglePull_coord,Finset.mul_sum]
    apply Submodule.sum_mem
    intro k _
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (cartesianSpan_step (ih _) _)

theorem cartesianSpan_stable (hf : f ∈ cartesianSpan d) : anglePull S f ∈ cartesianSpan d := by
  unfold cartesianSpan at hf
  induction hf using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    exact cartesianSpan_mono (Nat.le_of_lt_succ i.1.isLt) (anglePull_monomial S i.2)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

variable (ρ : SphereLaw)

def centeredAngles (d : ℕ) : Submodule ℂ AngleTest :=
  cartesianSpan d ⊓ LinearMap.ker (ρ.moment 1)

theorem centeredAngles_finite (d : ℕ) : FiniteDimensional ℂ (centeredAngles ρ d) := by
  letI := cartesianSpan_finite d
  exact Submodule.finiteDimensional_of_le (show centeredAngles ρ d ≤ cartesianSpan d from inf_le_left)

theorem centeredAngles_mean (hf : f ∈ centeredAngles ρ d) : (∫ ω, f ω ∂ρ.μ) = 0 := by
  rw [← ρ.average]
  exact hf.2

theorem centeredAngles_stable (hf : f ∈ centeredAngles ρ d) :
    anglePull S f ∈ centeredAngles ρ d := by
  refine ⟨cartesianSpan_stable S hf.1,LinearMap.mem_ker.mpr ?_⟩
  rw [ρ.average]
  exact (ρ.invariant S f).trans (centeredAngles_mean ρ hf)

#print axioms XuGap.anglePull_monomial
#print axioms XuGap.cartesianSpan_stable
#print axioms XuGap.centeredAngles_finite
#print axioms XuGap.centeredAngles_mean
#print axioms XuGap.centeredAngles_stable

end XuGap
