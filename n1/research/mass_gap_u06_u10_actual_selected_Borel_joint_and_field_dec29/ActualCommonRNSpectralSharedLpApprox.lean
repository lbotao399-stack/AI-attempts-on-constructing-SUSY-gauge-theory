import XuGap.ActualCommonRNSpectralCompactLp
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported
namespace XuGap
/-- One compact approximation of a bounded Borel function with respect
to the sum of finitely many actual scalar measures works in every
dominated scalar L² space. No vector-dependent incompatible approximants. -/
theorem actualSharedLpApprox (μ:Measure FourMomentum) [μ.Regular] [IsFiniteMeasure μ]
    (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    ∃ c:ℕ→(C_c(FourMomentum,ℂ)),∀ (ν:Measure FourMomentum) [ν.Regular] (_hν:ν≤μ)
      (hF:MemLp f 2 ν),
      Tendsto (fun n=>actualCompactToLp ν (c n)) atTop (𝓝 (hF.toLp f)):=by
  obtain ⟨C,hBound⟩:=hf.2
  have hMem:MemLp f 2 μ:=MemLp.of_bound hf.1.aestronglyMeasurable C (Eventually.of_forall hBound)
  let a:=hMem.toLp f
  have h: a∈closure (range (actualCompactToLp μ)) := actualCompactToLp_denseRange μ a
  obtain ⟨s,hs,ht⟩:=mem_closure_iff_seq_limit.1 h
  choose c hc using hs
  have hh:Tendsto (fun n=>actualCompactToLp μ (c n)) atTop (𝓝 a):=by simpa only [hc] using ht
  refine ⟨c,?_⟩
  intro ν inst hν hF
  rw [tendsto_iff_dist_tendsto_zero] at hh ⊢
  apply squeeze_zero (fun n=>dist_nonneg) _ hh
  intro n
  have he:edist (actualCompactToLp ν (c n)) (hF.toLp f)≤edist (actualCompactToLp μ (c n)) a:=by
    unfold a actualCompactToLp
    rw [Lp.edist_toLp_toLp,Lp.edist_toLp_toLp]
    exact eLpNorm_mono_measure _ hν
  rwa [edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff dist_nonneg] at he
#print axioms XuGap.actualSharedLpApprox
end XuGap
