import Step05ActualExternalBankEvenOutputSupport432
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Literal original finite coefficientwise integration from
ActualChronologicalConnectedFullBank432, then output-support parity
is preserved under the same scalar integral. No extra probability.
Actual physical integrability remains source-specific. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
variable {ExtLabel Out:Type}[LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
local notation "Ext"=>ExteriorAlgebra ℂ (Out→₀ℂ)

def actualCoefficientIntegral {Z:Type*}[MeasurableSpace Z]
    (μ:Measure Z)(V:Z→Ext):Ext:=
  ∑o:Finset Out,(∫z,actualOutputCoefficient o (V z) ∂μ) • actualOutputBasis o

theorem actualCoefficientIntegral_read {Z:Type*}[MeasurableSpace Z]
    (μ:Measure Z)(V:Z→Ext)(o:Finset Out):
    actualOutputCoefficient o (actualCoefficientIntegral μ V)=
      ∫z,actualOutputCoefficient o (V z) ∂μ:=by
  classical
  unfold actualCoefficientIntegral actualOutputCoefficient
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self]
  rw [Finset.sum_eq_single o]
  · simp
  · intro x hx hxo
    simp [Finsupp.single_apply,Ne.symm hxo]
  · simp

theorem actualCoefficientIntegralPreservesOutputParity432
    {Z:Type*}[MeasurableSpace Z](μ:Measure Z)
    (odd:ExtLabel→Bool)(V:Z→Finset ExtLabel→Ext)
    (h:∀z I o,actualOutputCoefficient o (V z I)≠0→
      o.card%2=actualExternalOddCount432 odd I%2):
    actualEvenExternalBank432 odd (fun I=>actualCoefficientIntegral μ (fun z=>V z I)):=by
  apply actualEvenExternalBankOfOutputSupport432
  intro I o hne
  by_contra hb
  apply hne
  rw [actualCoefficientIntegral_read]
  have hz:∀z,actualOutputCoefficient o (V z I)=0:=fun z=>by
    by_contra hn
    exact hb (h z I o hn)
  simp [hz]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCoefficientIntegralPreservesOutputParity432

