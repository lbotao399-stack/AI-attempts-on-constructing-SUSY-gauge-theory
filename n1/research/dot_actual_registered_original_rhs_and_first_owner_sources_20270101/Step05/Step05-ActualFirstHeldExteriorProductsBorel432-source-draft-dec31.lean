import ActualThreeListPhysicalWordProducer432
import ActualExteriorL1Submultiplicative432
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Original finite exterior basis read: closure under genuine
noncommutative ordered products and external marked partitions.
No measurable-space oracle on an abstract exterior algebra. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851 MeasureTheory
open scoped BigOperators
noncomputable section
variable {Z O:Type*}[MeasurableSpace Z][LinearOrder O][Fintype O]
local notation "Ext" => ExteriorAlgebra ℂ (O→₀ℂ)

def actualHeldExteriorBorel432 (F:Z→Ext):Prop:=
  ∀out:Finset O,Measurable (fun z=>actualOutputCoefficient out (F z))

theorem actualHeldExteriorConstBorel432 (F:Ext):actualHeldExteriorBorel432 (fun _ :Z=>F):=by
  intro out; exact measurable_const

theorem actualHeldExteriorSmulBorel432 (a:Z→ℂ)(F:Z→Ext)(ha:Measurable a)
    (hF:actualHeldExteriorBorel432 F):actualHeldExteriorBorel432 (fun z=>a z • F z):=by
  intro out
  simpa only [map_smul,smul_eq_mul] using ha.mul (hF out)

theorem actualHeldExteriorMulBorel432 (F G:Z→Ext)(hF:actualHeldExteriorBorel432 F)
    (hG:actualHeldExteriorBorel432 G):actualHeldExteriorBorel432 (fun z=>F z*G z):=by
  classical
  intro out
  simp_rw [actualExteriorProductCoefficient]
  exact Finset.measurable_sum _ (fun A _=>Finset.measurable_sum _ (fun B _=>
    ((hF A).mul (hG B)).mul measurable_const))

theorem actualHeldExteriorListProdBorel432 (L:List (Z→Ext))
    (hL:∀f∈L,actualHeldExteriorBorel432 f):
    actualHeldExteriorBorel432 (fun z=>(L.map (fun f=>f z)).prod):=by
  induction L with
  | nil=>exact actualHeldExteriorConstBorel432 1
  | cons f L ih=>
    exact actualHeldExteriorMulBorel432 f _
      (hL f (by simp)) (ih (fun g hg=>hL g (by simp [hg])))

variable {E:Type*}[LinearOrder E][Fintype E]

theorem actualHeldExternalMarkedProductBorel432 (odd:E→Bool)
    (F G:Z→Finset E→Ext)(hF:∀I,actualHeldExteriorBorel432 (fun z=>F z I))
    (hG:∀J,actualHeldExteriorBorel432 (fun z=>G z J))(S:Finset E):
    actualHeldExteriorBorel432 (fun z=>Step17Source.Occupied.HardTwo.actualEvaluatedExternalProduct
      odd (F z) (G z) S):=by
  classical
  intro out
  simp only [Step17Source.Occupied.HardTwo.actualEvaluatedExternalProduct,map_sum]
  apply Finset.measurable_sum
  intro I _
  apply Finset.measurable_sum
  intro J _
  by_cases h:Disjoint I J∧I∪J=S
  · simp only [if_pos h]
    exact actualHeldExteriorSmulBorel432 _ _ measurable_const
      (actualHeldExteriorMulBorel432 _ _ (hF I) (hG J)) out
  · simp only [if_neg h,map_zero]
    exact measurable_const

variable {N:ℕ+}
theorem actualFirstInheritedOldProductBorel432 (odd:E→Bool)
    (L:List (Z→Finset E→InheritedPhysicalExt N))
    (hL:∀a∈L,∀I,actualHeldExteriorBorel432 (fun z=>a z I))(S:Finset E):
    actualHeldExteriorBorel432 (fun z=>actualInheritedOldProduct odd (L.map (fun a=>a z)) S):=by
  induction L generalizing S with
  | nil=>exact actualHeldExteriorConstBorel432 (if S=∅ then 1 else 0)
  | cons a L ih=>
    exact actualHeldExternalMarkedProductBorel432 odd a _ (hL a (by simp))
      (fun I=>ih (fun b hb=>hL b (by simp [hb])) I) S

end
end Step17Source.Occupied.Marked
