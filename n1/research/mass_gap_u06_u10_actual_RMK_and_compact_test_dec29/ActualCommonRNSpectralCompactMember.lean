import XuGap.ActualCommonRNSpectralCompactSymbol
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
 (B:ℕ→H→L[ℂ]H) (f:C_c(FourMomentum,ℝ))
/-- Uniform compact symbol approximation in the actual countable primitive
roster pays membership in its original operator-norm closure. -/
theorem actualCompactRead_mem
    (hApprox:∀ ε:ℝ,0<ε→∃ n:ℕ,∃ g:C_c(FourMomentum,ℝ),
      B n=S.read (actualCompactRealSymbol g)∧∀ p,‖f p-g p‖<ε):
    S.read (actualCompactRealSymbol f)∈closure (range B):=by
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨n,g,hg,hfg⟩:=hApprox (ε/2) (by linarith)
  refine ⟨B n,mem_range_self n,?_⟩
  rw [dist_eq_norm,hg,←S.sub (actualCompactRealSymbol_bounded f) (actualCompactRealSymbol_bounded g)]
  have hB:BoundedSymbol (fun p=>actualCompactRealSymbol f p-actualCompactRealSymbol g p):=
    ⟨(actualCompactRealSymbol_bounded f).1.sub (actualCompactRealSymbol_bounded g).1,ε/2,
      fun p=>by simp only [actualCompactRealSymbol,←Complex.ofReal_sub,Complex.norm_real]; exact (hfg p).le⟩
  refine (S.cost hB (ε/2) (fun p=>?_)).trans_lt (by linarith)
  simp only [actualCompactRealSymbol,←Complex.ofReal_sub,Complex.norm_real]
  exact (hfg p).le
#print axioms XuGap.actualCompactRead_mem
end XuGap
