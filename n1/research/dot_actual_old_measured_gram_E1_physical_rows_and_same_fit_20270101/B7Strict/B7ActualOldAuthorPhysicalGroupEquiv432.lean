import XuGap.ActualSU2HaarU01
import YM.CF.Matter.Rep

/-! The actual source group and the patched author SU2 subgroup have the same
fundamental matrices. No assertion about interacting field measures. -/
noncomputable section
namespace B7ActualOldAuthorPhysicalGroup
open MeasureTheory
abbrev Old := XuGap.ActualSU2HaarU01.SU2
abbrev Target := YM.CF.SU.E

def groupEquiv : Old ≃* Target where
  toFun u := ⟨⟨u.val.val,u.val.property⟩,u.property⟩
  invFun u := ⟨⟨u.val.val,u.val.property⟩,u.property⟩
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl
  map_mul' u v := rfl

theorem fundamental (u : Old) :
    YM.CF.SU.fund (groupEquiv u) = XuGap.ActualSU2HaarU01.mat u := rfl

theorem continuous_groupEquiv : Continuous groupEquiv :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun u => u.val.property) |>.subtype_mk (fun u => u.property)

theorem continuous_groupEquiv_symm : Continuous groupEquiv.symm :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun u => u.val.property) |>.subtype_mk (fun u => u.property)

-- Both normalized Haar measures use the whole compact subgroup. A
-- topology/Borel transport client may use compact Haar uniqueness, not a
-- comparison of any interacting plaquette densities.
end B7ActualOldAuthorPhysicalGroup
