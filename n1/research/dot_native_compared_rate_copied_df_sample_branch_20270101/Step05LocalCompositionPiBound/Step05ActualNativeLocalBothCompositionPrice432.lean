import Step05ActualNativeLocalOuterCompositionPrice432

/-! Two actual C^k germs: the inner may itself be a local physical
implicit branch. Use its actual open neighborhood and a smaller open
neighborhood where the image lies in the outer domain. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Topology ContDiff
open Filter

theorem rawTopNativeLocalBothCompositionPrice432
    {E F G:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
      [NormedAddCommGroup F][NormedSpace ℝ F][NormedAddCommGroup G][NormedSpace ℝ G]
    (f:E→F)(g:F→G)(x:E)(k:ℕ)
    (hf:ContDiffAt ℝ k f x)(hg:ContDiffAt ℝ k g (f x))
    (C D:ℝ)
    (hC:∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i g (f x)‖≤C)
    (hD:∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖≤D^i):
    ‖iteratedFDeriv ℝ k (g∘f) x‖≤(k.factorial:ℝ)*C*D^k:=by
  have hgc:ContDiffWithinAt ℝ k g Set.univ (f x):=hg.contDiffWithinAt
  obtain ⟨t,ht,hx,hts⟩:=hgc.contDiffOn' (m:=k) le_rfl (by simp)
  have hOn:ContDiffOn ℝ k g t:=by simpa using hts
  have hfc:ContDiffWithinAt ℝ k f Set.univ x:=hf.contDiffWithinAt
  obtain ⟨r,hr,hrx,hrs⟩:=hfc.contDiffOn' (m:=k) le_rfl (by simp)
  have hFr:ContDiffOn ℝ k f r:=by simpa using hrs
  have hpre:f ⁻¹' t∈𝓝 x:=hf.continuousAt.tendsto (ht.mem_nhds hx)
  have hnr:r∩f ⁻¹' t∈𝓝 x:=inter_mem (hr.mem_nhds hrx) hpre
  obtain ⟨s,hs,hsOpen,hxs⟩:=mem_nhds_iff.mp hnr
  have hFs:ContDiffOn ℝ k f s:=hFr.mono (hs.trans Set.inter_subset_left)
  have hMaps:Set.MapsTo f s t:=fun a ha=>(hs ha).2
  have hCc:∀ i : ℕ, i ≤ k → ‖iteratedFDerivWithin ℝ i g t (f x)‖≤C:=by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ ht hx]
    exact hC i hi
  have hDd:∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i f s x‖≤D^i:=by
    intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen _ hsOpen hxs]
    exact hD i h1 hi
  have h:=norm_iteratedFDerivWithin_comp_le hOn hFs (show (k:ℕ∞ω)≤k by rfl)
    ht.uniqueDiffOn hsOpen.uniqueDiffOn hMaps hxs hCc hDd
  rwa [iteratedFDerivWithin_of_isOpen _ hsOpen hxs] at h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalBothCompositionPrice432
