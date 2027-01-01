import Step05ActualExternalBankParityCoefficientIntegral432

noncomputable section

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
variable {ExtLabel Out:Type}[LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
local notation "Ext"=>ExteriorAlgebra ℂ (Out→₀ℂ)

theorem actualCoefficientIntegralPreservesAEOutputParity432
    {Z:Type*}[MeasurableSpace Z](μ:Measure Z)
    (odd:ExtLabel→Bool)(V:Z→Finset ExtLabel→Ext)
    (h:∀I o,∀ᵐz ∂μ,actualOutputCoefficient o (V z I)≠0→
      o.card%2=actualExternalOddCount432 odd I%2):
    actualEvenExternalBank432 odd (fun I=>actualCoefficientIntegral μ (fun z=>V z I)):=by
  apply actualEvenExternalBankOfOutputSupport432
  intro I o hne
  by_contra hb
  apply hne
  rw [actualCoefficientIntegral_read]
  have hz:(fun z=>actualOutputCoefficient o (V z I))=ᵐ[μ] (fun _=>0):=
    (h I o).mono (fun z hz=>by
      by_contra hn
      exact hb (hz hn))
  rw [integral_congr_ae hz,integral_zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCoefficientIntegralPreservesAEOutputParity432


