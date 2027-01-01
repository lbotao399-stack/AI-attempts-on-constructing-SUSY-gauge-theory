import TargetProductReadings.Normalize
import TargetProductReadings.RectangleBound

/-! A uniform polynomial bound for families of products follows from pointwise boundedness on pure tensors. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ℕ → TestSpace (Sites k) →ₗ[ℂ] ℂ}

theorem tensor_bound {E : Type} [NormedAddCommGroup E]
    (h : Separated D)
    (hc : ∀ n, Continuous (fun u : Inputs D => A n (Boundary.tensor (vals u))))
    (hb : ∀ u, InBox u D → ∃ C : ℝ, ∀ n, ‖A n (Boundary.tensor u)‖ ≤ C)
    (u : E → Factors k) (hi : ∀ ξ, InBox (u ξ) D)
    (hg : ∀ i s, Grows (fun ξ => gauge s (u ξ i))) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ n ξ, ‖A n (Boundary.tensor (u ξ))‖ ≤ C * weight p ξ := by
  obtain ⟨C,s,r,hC,hr,H⟩ := rectangle_bound h hc hb
  obtain ⟨a,ga,ha,hs⟩ := common_factor hg s hr
  obtain ⟨B,p,hB,hp⟩ := (ga.pow (fun ξ => (ha ξ).le) k).mul (grows_const C) (fun _ => hC)
  refine ⟨B,p,hB,fun n ξ => le_trans ?_ (hp ξ)⟩
  have ht := H ((a ξ : ℂ)⁻¹ • u ξ)
    (fun i => supported_scale (h.compact i).isClosed (hi ξ i) _) (hs ξ) n
  rw [tensor_rescale,map_smul,norm_smul,norm_pow,norm_inv,Complex.norm_of_nonneg (ha ξ).le,
    inv_pow] at ht
  exact (inv_mul_le_iff₀ (pow_pos (ha ξ) k)).mp ht

end
end TargetReconstruction.UniformOrder
