import ActualChronologicalConnectedFullBank432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! Literal actual exterior coefficient bank. The complete
physical colour action is ExteriorAlgebra.map on the genuine
signed slot space, not a scalar identity of chosen basis terms.
This exact original coefficientwise integral and external
product preserve the full algebra map. -/
noncomputable section
open scoped BigOperators
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
variable {Out:Type*}[Fintype Out][LinearOrder Out]
local notation "Ext" => CoeffExt (Out:=Out)

/-- Actual original sorted exterior basis is the only coordinate
basis; the colour action operates before coefficients are read. -/
def actualOldExteriorSlotAction432(T:(Out→₀ℂ)→ₗ[ℂ](Out→₀ℂ)):Ext→ₐ[ℂ]Ext:=
  ExteriorAlgebra.map T

theorem actualOldExteriorCoefficientExpansion432
    (L:Ext→ₗ[ℂ]Ext)(v:Ext)(p:Finset Out):
    actualOutputCoefficient p (L v)=
      ∑o:Finset Out,actualOutputCoefficient o v*
        actualOutputCoefficient p (L (actualOutputBasis o)):=by
  conv_lhs=>rw [←(actualOutputBasis (O:=Out)).sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,actualOutputCoefficient,Module.Basis.coord_apply]

/-- Finite coefficientwise original integration commutes with a
single fixed complete physical exterior linear action. Every
original component coordinate has actual integrability. No
independent Gaussian, no per-individual colour covariance. -/
theorem actualOldCoefficientIntegralExteriorAction432
    {Z:Type*}[MeasurableSpace Z](μ:Measure Z)(V:Z→Ext)(L:Ext→ₗ[ℂ]Ext)
    (hInt:∀o:Finset Out,Integrable (fun z=>actualOutputCoefficient o (V z)) μ):
    L (actualCoefficientIntegral μ V)=actualCoefficientIntegral μ (fun z=>L (V z)):=by
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext p
  change actualOutputCoefficient p (L (actualCoefficientIntegral μ V))=
    actualOutputCoefficient p (actualCoefficientIntegral μ (fun z=>L (V z)))
  rw [actualOldExteriorCoefficientExpansion432,actualCoefficientIntegral_read]
  simp only [actualCoefficientIntegral_read]
  have hFunc:(fun z=>actualOutputCoefficient p (L (V z)))=
      fun z=>∑o:Finset Out,actualOutputCoefficient o (V z)*
        actualOutputCoefficient p (L (actualOutputBasis o)):=by
    funext z
    exact actualOldExteriorCoefficientExpansion432 L (V z) p
  rw [hFunc,integral_finset_sum]
  · simp_rw [integral_mul_const]
  · intro o ho
    exact (hInt o).mul_const _

variable {E:Type*}[Fintype E][LinearOrder E]
local notation "Bank" => ExternalBank (ExtLabel:=E)(Out:=Out)
def actualOldExteriorBankAction432(T:(Out→₀ℂ)→ₗ[ℂ](Out→₀ℂ))(F:Bank):Bank:=
  fun I=>actualOldExteriorSlotAction432 T (F I)

theorem actualOldExteriorBankAction_prod432(T:(Out→₀ℂ)→ₗ[ℂ](Out→₀ℂ))
    (odd:E→Bool)(F G:Bank):
    actualOldExteriorBankAction432 T (actualEvaluatedExternalProduct odd F G)=
      actualEvaluatedExternalProduct odd (actualOldExteriorBankAction432 T F)
        (actualOldExteriorBankAction432 T G):=by
  classical
  funext I
  unfold actualOldExteriorBankAction432 actualEvaluatedExternalProduct
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro A ha
  apply Finset.sum_congr rfl
  intro B hb
  split <;> simp [map_smul,map_mul]

theorem actualOldExteriorBankAction_ordered432(T:(Out→₀ℂ)→ₗ[ℂ](Out→₀ℂ))
    (odd:E→Bool)(l:List Bank):
    actualOldExteriorBankAction432 T (actualFullBankOrderedProd odd l)=
      actualFullBankOrderedProd odd (l.map (actualOldExteriorBankAction432 T)):=by
  induction l with
  | nil=>
    funext I
    simp [actualFullBankOrderedProd,actualFullBankUnit,actualOldExteriorBankAction432]
    split <;> simp
  | cons A l ih=>
    simp only [actualFullBankOrderedProd,List.map_cons,actualOldExteriorBankAction_prod432,ih]

end Step17Source.Occupied.Marked
