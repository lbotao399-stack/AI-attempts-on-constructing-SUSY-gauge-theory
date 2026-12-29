import XuGap.ActualCommonRNOddRoster
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators ENNReal
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (B:H→L[ℂ]H) (hB:∀ A,MeasurableSet A→Commute (p A) B)

include hDense hGround hTrans hB in
theorem actualRNBoundedPrimitive_densityBound (u:H):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      actualCommonCentralRN p P (B u) l≤‖B‖^2*actualCommonCentralRN p P u l:=by
  have h := actualCentralRN_operatorBound (actualCommonCenterMeasure p P) p B
    (fun _:ℕ=>u) hB
    (fun _=>actualCommonCentralRN p P u) (fun _=>actualCommonCentralRN p P (B u))
    (fun _=>actualCommonCentralRN_integrable p P _) (fun _=>actualCommonCentralRN_integrable p P _)
    (fun _=>actualCommonCentralRN_read p P hDense hGround hTrans u)
    (fun _=>actualCommonCentralRN_read p P hDense hGround hTrans (B u))
  exact h.mono (fun l hl=>hl 0)

include hDense hGround hTrans hB in
/-- Local norm inequality for every finite complex roster combination on
one common conull set. The bounded primitive is literal original B
commuting all central spectral projections. The output roster is B w,
not independently fitted fiber columns. -/
theorem actualRNBoundedPrimitive_ae (w:ℕ→H):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,∀ n:ℕ,∀ a:Fin n→ℂ,
      (actualCommonRNGramQuad p P (fun i=>B (w i)) a l).re≤
        ‖B‖^2*(actualCommonRNGramQuad p P w a l).re:=by
  have hq:∀ n:ℕ,∀ a:Fin n→ℚ×ℚ,
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
      (actualCommonRNGramQuad p P (fun i=>B (w i)) (fun i=>actualRatComplex (a i)) l).re≤
      ‖B‖^2*(actualCommonRNGramQuad p P w (fun i=>actualRatComplex (a i)) l).re:=by
    intro n a
    let c:Fin n→ℂ:=fun i=>actualRatComplex (a i)
    let u:=∑ i,c i•w i
    filter_upwards [actualCommonRNGramQuad_ae p P hDense hGround hTrans w c,
      actualCommonRNGramQuad_ae p P hDense hGround hTrans (fun i=>B (w i)) c,
      actualRNBoundedPrimitive_densityBound p P hDense hGround hTrans B hB u] with l h1 h2 h3
    change actualCommonRNGramQuad p P w c l=(actualCommonCentralRN p P u l:ℂ) at h1
    change actualCommonRNGramQuad p P (fun i=>B (w i)) c l=
      (actualCommonCentralRN p P (∑ i,c i•B (w i)) l:ℂ) at h2
    have hu:B u=∑ i,c i•B (w i):=by simp [u,map_sum,map_smul]
    rw [←hu] at h2
    change (actualCommonRNGramQuad p P (fun i=>B (w i)) c l).re≤
      ‖B‖^2*(actualCommonRNGramQuad p P w c l).re
    rwa [h1,h2,Complex.ofReal_re,Complex.ofReal_re]
  have hall:=ae_all_iff.2 (fun n=>ae_all_iff.2 (hq n))
  filter_upwards [hall] with l h
  intro n a
  have hD:DenseRange (fun b:Fin n→ℚ×ℚ=>fun i=>actualRatComplex (b i)):=
    DenseRange.piMap (fun _=>actualRatComplex_dense)
  refine hD.induction_on a ?_ (h n)
  have hc (u:ℕ→H):Continuous (fun a:Fin n→ℂ=>actualCommonRNGramQuad p P u a l):=by
    unfold actualCommonRNGramQuad
    fun_prop
  exact isClosed_le (Complex.continuous_re.comp (hc _))
    (continuous_const.mul (Complex.continuous_re.comp (hc w)))

#print axioms XuGap.actualRNBoundedPrimitive_densityBound
#print axioms XuGap.actualRNBoundedPrimitive_ae
end XuGap
