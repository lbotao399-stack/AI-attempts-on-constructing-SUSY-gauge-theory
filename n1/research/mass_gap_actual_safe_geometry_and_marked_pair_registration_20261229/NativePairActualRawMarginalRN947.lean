import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
namespace XuGap.NativePairActualRawMarginalRN947
noncomputable section
open MeasureTheory Set
open scoped ENNReal

/-- The original all-rank raw pair measure includes the nonnegative
undivided word and normalized conditional history, and terminal is the
literal last-field read. The source must have finite raw mass, an
absolutely continuous terminal pushforward and the exact RN identity
with its original held-terminal coefficient K. These are the original
Readings suppliers, not properties of individual signed stationary
records. No arbitrary fitted density or pointwise scalar division. -/
theorem actual_raw_terminal_marginal {X Ω I:Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] [Fintype I] (μ:Measure X) [IsFiniteMeasure μ]
    (raw: I→Measure Ω) (hfinite:∀ i,IsFiniteMeasure (raw i))
    (terminal:Ω→X) (hterminal:Measurable terminal)
    (hAC:∀ i,(raw i).map terminal ≪ μ)
    (K:I→X→ℝ)
    (hK:∀ i,K i =ᵐ[μ] fun U=>(((raw i).map terminal).rnDeriv μ U).toReal):
    (∀ i,Integrable (K i) μ) ∧
    (∀ᵐ U ∂μ,∀ i,0≤K i U) ∧
    (∀ i,∫ U,K i U ∂μ=(raw i).real univ):=by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i
    letI : IsFiniteMeasure (raw i):=hfinite i
    exact Measure.integrable_toReal_rnDeriv.congr (hK i).symm
  · apply ae_all_iff.mpr
    intro i
    filter_upwards [hK i] with U hU
    rw [hU]
    exact ENNReal.toReal_nonneg
  · intro i
    letI : IsFiniteMeasure (raw i):=hfinite i
    calc
      _=∫ U,(((raw i).map terminal).rnDeriv μ U).toReal ∂μ:=integral_congr_ae (hK i)
      _=((raw i).map terminal).real univ:=Measure.integral_toReal_rnDeriv (hAC i)
      _=(raw i).real univ:=by
        rw [measureReal_def,measureReal_def,Measure.map_apply hterminal MeasurableSet.univ,preimage_univ]

end
end XuGap.NativePairActualRawMarginalRN947
#print axioms XuGap.NativePairActualRawMarginalRN947.actual_raw_terminal_marginal
