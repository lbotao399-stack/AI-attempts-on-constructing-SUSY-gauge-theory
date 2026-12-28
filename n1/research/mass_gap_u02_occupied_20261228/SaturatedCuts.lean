import XuGap.MeasuredSupport

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Cut integrands at the first surviving degree
-/

variable {r : XuGap.ActualU1FiniteRegulator} {c : r.gaugeConfig → ℂ} {z : SourceRow r}
    {l : List (SourceRow r)} (i : Fin l.length) (U : r.gaugeConfig)
    (e : modeCount r U = (l.eraseIdx i.val).length)

include e

theorem exact_raw_cut :
    cutIntegrand (weighted r original) z l i c U ≠ 0 ↔ activeCut z l i c U := by
  refine ⟨active_when_nonzero (fun U => support_original r U) i U,?_⟩
  rintro ⟨a,b,t,h⟩
  refine (weighted_ne i U).mpr ⟨a,b,t,?_⟩
  let s := atLinks (l.eraseIdx i.val) U
  have d : modeCount r U = s.length := e.trans (links_length _ _).symm
  have v : original U (blade s.get) ≠ 0 := by
    rw [original,field_read]
    exact (exact_saturation r U a _ d).mpr h.sees
  rwa [← letters_blade,List.ofFn_get] at v

theorem exact_dx_cut :
    cutIntegrand (weighted r centeredSource) z l i c U ≠ 0 ↔ activeCut z l i c U := by
  refine ⟨active_when_nonzero (fun U => support_centered r U) i U,?_⟩
  rintro ⟨a,b,t,h⟩
  refine (weighted_ne i U).mpr ⟨a,b,t,?_⟩
  let s := atLinks (l.eraseIdx i.val) U
  have d : modeCount r U = s.length := e.trans (links_length _ _).symm
  have v := (leading_exact r U a s.get d).mpr h.sees
  rwa [← letters_blade,List.ofFn_get] at v

#print axioms XuGap.OriginalMeasure.Occupied.exact_raw_cut
#print axioms XuGap.OriginalMeasure.Occupied.exact_dx_cut

end XuGap.OriginalMeasure.Occupied
