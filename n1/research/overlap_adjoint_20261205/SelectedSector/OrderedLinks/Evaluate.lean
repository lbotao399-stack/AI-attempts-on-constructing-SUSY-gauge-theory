import OrderedLinks.Chain
import OrderedLinks.Parameters

/-! Evaluate the multilinear derivative at unit coordinate vectors. The full color operator norm is taken after differentiating the block. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} {t : ℝ} {V : Config m}
    {h : Fin n → Link m → Fin 3 → ℝ}

theorem evaluate {f : (Fin n → ℝ) → F} {g : Config m → F} {N : ℕ}
    (le : n ≤ N) (c : ContDiff ℝ N f)
    (same : f =ᶠ[𝓝 0] (g ∘ ordered (slots h) V t)) :
    regular t g h V ∧
    ‖successive t g h V‖ ≤ ‖iteratedFDeriv ℝ n f 0‖ := by
  let v := fun i => (Pi.single i 1 : Fin n → ℝ)
  have e : ∀ᶠ y : Fin n → ℝ in 𝓝 0,
      g (flow t h y V) = f (0 + ∑ i, y i • v i) := by
    filter_upwards [same] with y hy
    rw [flow_eq,zero_add,show ∑ i, y i • v i = y from expansion y]
    exact hy.symm
  obtain ⟨r,b⟩ := chain v (c.of_le (by exact_mod_cast le)) e
  refine ⟨r,?_⟩
  rw [b]
  refine (ContinuousMultilinearMap.le_opNorm _ v).trans_eq ?_
  simp [v,Pi.norm_single]

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.evaluate
