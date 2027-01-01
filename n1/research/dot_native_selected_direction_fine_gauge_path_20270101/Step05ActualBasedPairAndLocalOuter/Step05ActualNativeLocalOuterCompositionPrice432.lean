import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! For the actual local IFT branch, only its germ is smooth. Use a
genuine open neighborhood of its fixed finite input, not global
smoothness of an arbitrary selector. Exact composition derivative
bound uses only the derivatives at the original flat point. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Topology ContDiff
open Filter

theorem rawTopNativeLocalOuterCompositionPrice432
    {E F G:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
      [NormedAddCommGroup F][NormedSpace ℝ F][NormedAddCommGroup G][NormedSpace ℝ G]
    (f:E→F)(g:F→G)(x:E)(k:ℕ)
    (hf:ContDiff ℝ k f)(hg:ContDiffAt ℝ k g (f x))
    (C D:ℝ)
    (hC:∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i g (f x)‖≤C)
    (hD:∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖≤D^i):
    ‖iteratedFDeriv ℝ k (g∘f) x‖≤(k.factorial:ℝ)*C*D^k:=by
  have hgc:ContDiffWithinAt ℝ k g Set.univ (f x):=hg.contDiffWithinAt
  obtain ⟨t,ht,hx,hs⟩:=hgc.contDiffOn' (m:=k) le_rfl (by simp)
  have hOn:ContDiffOn ℝ k g t:=by simpa using hs
  let s:=f ⁻¹' t
  have hsOpen:IsOpen s:=ht.preimage hf.continuous
  have hxs:x∈s:=hx
  have hMaps:Set.MapsTo f s t:=fun _ h=>h
  have hCc:∀ i : ℕ, i ≤ k → ‖iteratedFDerivWithin ℝ i g t (f x)‖≤C:=by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ ht hx]
    exact hC i hi
  have hDd:∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i f s x‖≤D^i:=by
    intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen _ hsOpen hxs]
    exact hD i h1 hi
  have h:=norm_iteratedFDerivWithin_comp_le hOn hf.contDiffOn (show (k:ℕ∞ω)≤k by rfl)
    ht.uniqueDiffOn hsOpen.uniqueDiffOn hMaps hxs hCc hDd
  rwa [iteratedFDerivWithin_of_isOpen _ hsOpen hxs] at h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalOuterCompositionPrice432
