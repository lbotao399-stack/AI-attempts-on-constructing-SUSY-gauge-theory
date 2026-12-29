import XuGap.ActualCommonRNGramFiber
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

theorem actualCommonCentralRN_measurable (u:H):Measurable (actualCommonCentralRN p P u):=
  ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)

theorem actualCommonCentralRNGram_measurable (u v:H):Measurable (actualCommonCentralRNGram p P u v):=by
  unfold actualCommonCentralRNGram
  have h (x:H):Measurable (fun l=>(actualCommonCentralRN p P x l:ℂ)):=
    Complex.continuous_ofReal.measurable.comp (actualCommonCentralRN_measurable p P x)
  fun_prop

theorem actualCommonRNGramQuad_measurable (w:ℕ→H) {n:ℕ} (a:Fin n→ℂ):
    Measurable (actualCommonRNGramQuad p P w a):=by
  unfold actualCommonRNGramQuad
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul (actualCommonCentralRNGram_measurable p P (w i) (w j))

/-- The common conull explicit Hilbert fiber carrier is measurable:
the apparently uncountable complex PSD condition is precisely a
countable rational test, by the same exact finite-prefix continuity. -/
theorem actualRNGramGood_measurable (w:ℕ→H):
    MeasurableSet {l:Λ|ActualRNGramGood p P w l}:=by
  have he:{l:Λ|ActualRNGramGood p P w l}=
    (⋂ i:ℕ,⋂ j:ℕ,{l:Λ|conj (actualCommonCentralRNGram p P (w i) (w j) l)=
      actualCommonCentralRNGram p P (w j) (w i) l})∩
    (⋂ n:ℕ,⋂ a:Fin n→ℚ×ℚ,{l:Λ|0≤(actualCommonRNGramQuad p P w (fun i=>actualRatComplex (a i)) l).re}):=by
    ext l
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,ActualRNGramGood]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1,fun n a=>h2 n (fun i=>actualRatComplex (a i))⟩
    · rintro ⟨h1,h2⟩
      refine ⟨h1,fun n a=>?_⟩
      have hD:DenseRange (fun b:Fin n→ℚ×ℚ=>fun i=>actualRatComplex (b i)):=
        DenseRange.piMap (fun _=>actualRatComplex_dense)
      refine hD.induction_on a ?_ (h2 n)
      have hc:Continuous (fun b:Fin n→ℂ=>actualCommonRNGramQuad p P w b l):=by
        unfold actualCommonRNGramQuad
        fun_prop
      exact isClosed_le continuous_const (Complex.continuous_re.comp hc)
  rw [he]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_eq_fun (Complex.continuous_conj.measurable.comp (actualCommonCentralRNGram_measurable p P (w i) (w j)))
      (actualCommonCentralRNGram_measurable p P (w j) (w i))
  · apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_le measurable_const (Complex.continuous_re.measurable.comp (actualCommonRNGramQuad_measurable p P w _))

#print axioms XuGap.actualCommonCentralRN_measurable
#print axioms XuGap.actualCommonCentralRNGram_measurable
#print axioms XuGap.actualRNGramGood_measurable
end XuGap
