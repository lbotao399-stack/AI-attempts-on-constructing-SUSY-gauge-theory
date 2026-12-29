import XuGap.ActualCommonRNGramFinite
import Mathlib.Topology.Instances.Rat
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
namespace XuGap
def actualRatComplex (a:ℚ×ℚ):ℂ:=
  Complex.equivRealProdCLM.symm ((a.1:ℝ),(a.2:ℝ))

theorem actualRatComplex_dense:DenseRange actualRatComplex:=by
  exact (Complex.equivRealProdCLM.symm.surjective.denseRange).comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous

variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
/-- One countable intersection of exact rational word linear-combination
densities yields every finite complex Gram quadratic PSD at the SAME
point of the actual scalar center. -/
theorem actualCommonRNGramPSD_ae (w:ℕ→H):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,∀ n:ℕ,∀ a:Fin n→ℂ,
      0≤(actualCommonRNGramQuad p P w a l).re ∧
      (actualCommonRNGramQuad p P w a l).im=0:=by
  have hq:∀ n:ℕ,∀ a:Fin n→ℚ×ℚ,
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      0≤(actualCommonRNGramQuad p P w (fun i=>actualRatComplex (a i)) l).re ∧
      (actualCommonRNGramQuad p P w (fun i=>actualRatComplex (a i)) l).im=0:=by
    intro n a
    filter_upwards [actualCommonRNGramQuad_ae p P hDense hGround hTrans w (fun i=>actualRatComplex (a i))] with l hl
    change actualCommonRNGramQuad p P w (fun i=>actualRatComplex (a i)) l=
      (actualCommonCentralRN p P (∑ i,actualRatComplex (a i)•w i) l:ℂ) at hl
    rw [hl,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨ENNReal.toReal_nonneg,rfl⟩
  have hall:=ae_all_iff.2 (fun n=>ae_all_iff.2 (hq n))
  filter_upwards [hall] with l h
  intro n a
  have hD:DenseRange (fun b:Fin n→ℚ×ℚ=>fun i=>actualRatComplex (b i)):=
    DenseRange.piMap (fun _=>actualRatComplex_dense)
  refine hD.induction_on a ?_ (h n)
  have hcont:Continuous (fun b:Fin n→ℂ=>actualCommonRNGramQuad p P w b l):=by
    unfold actualCommonRNGramQuad
    fun_prop
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
    (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)

#print axioms XuGap.actualRatComplex_dense
#print axioms XuGap.actualCommonRNGramPSD_ae
end XuGap
