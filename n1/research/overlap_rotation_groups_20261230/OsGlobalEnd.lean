import OsLocalLaw
import OsGlobalLaw
import OsContinuousAction
import OsSimpleEnd

/-!
# Globalization of a noncommutative group germ and the strongly continuous Lorentz action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem globalize : GlobalClaim := by
  intro G K _ _ _ _ _ _ f h
  obtain ⟨U,D⟩ := neighborhood h
  let F : G →* K := {
    toFun := extended D
    map_one' := extended_one D
    map_mul' := product_of_increment (extended_one D) (extended_local D) }
  refine ⟨F, extended_agrees D, ?_⟩
  intro B e
  exact global_hom_unique (e.trans (extended_agrees D).symm)

theorem lorentz_extension : LorentzClaim := by
  intro H _ _ f h c
  letI : IsTopologicalGroup SL2 := sl_group
  letI : LocPathConnectedSpace SL2 := sl_local
  letI : SimplyConnectedSpace SL2 := sl_simple
  obtain ⟨F,e,u⟩ := globalize h
  exact ⟨F, ⟨e,fun v => strongly_continuous F e v (c v)⟩,fun B hB => u B hB.1⟩

#print axioms OsReflection.globalize
#print axioms OsReflection.lorentz_extension
end OsReflection
