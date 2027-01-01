import TargetSectorTransfer.Algebra
import TargetSectorTransfer.Words
import TargetSectorTransfer.Pass
import TargetReconstruction.ChargeExtension

/-! The charge-transfer statement of Step 21(b), with the original two variations. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- Charges of the average give charges on almost every sector on its entire smooth domain. -/
theorem sectorCharges : SectorCharges := by
  intro V _ _ o T W R hb S _ P F dec δ δstar Q Qstar D
  obtain ⟨b,hb⟩ := hb
  filter_upwards [word_charges W R ⟨b,hb⟩ dec D, pass_star dec hb (star_field W D),
    pass_mixed dec hb (mixed W D), pass_pure dec hb (pure W D)] with s hw hs hm hp
  obtain ⟨A,B,C⟩ := hw
  obtain ⟨A',B',h,_,_⟩ := chargeExtension V o (F s) δ δstar A B (dec.wightman s)
    (dec.regular s) (dec.unique s) (replace_star C hs) hm hp
  exact ⟨A',B',h⟩

#print axioms TargetReconstruction.SectorTransfer.sectorCharges

end
end TargetReconstruction.SectorTransfer
