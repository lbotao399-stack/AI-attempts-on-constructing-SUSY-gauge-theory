import GapFromTarget.Sectors
import TargetReconstruction.Root

/-!
# One family of sectors for `Paper.SuperYangMills` and the mass gap

`gapRoot` proves `GapRoot`. It is conditional: `GapInputs` contains all steps that are not proved.
-/

open Paper TargetReconstruction

namespace GapFromTarget

attribute [local instance] TargetReconstruction.Inputs.group TargetReconstruction.Inputs.module

/-- **The root for the mass gap.** The inputs give the target theorem with a mass gap in almost every sector. -/
theorem gapRoot : GapRoot := by
  rintro ⟨X⟩
  obtain ⟨T, hT, hr, hc, hn⟩ := reconstruction X.V X.o X.G X.euclidean
  obtain ⟨S, mS, P, F, hd⟩ := sectors X.V X.o T hT hr X.countable
  obtain ⟨U, hu, hm⟩ := Compose.chooseFamily (j := X.j) (fun U => TargetReconstruction.Compose.Good U ∧ Gapped U) (Compose.targets X T hT hr hc hn hd)
  obtain ⟨N, a, β, Z, hpos, ha, hperiod, hβ, hz, hlim⟩ := limitNode X.V X.G X.j X.c X.N X.a X.β X.Z X.limit
  refine ⟨X.c, N, a, β, Z, S, mS, P, U, X.limit.cutoff, hpos, ha, hperiod, hβ, hz, hd.prob, hu.mono fun s h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, ?_⟩
  intro k l f hf
  obtain ⟨hi, hav⟩ := TargetReconstruction.Compose.average hc hd hm l f hf
  refine ⟨hi, ?_⟩
  rw [hav]
  exact hlim k l f hf

/-- The text of the target theorem with the gap, from the inputs. -/
theorem superYangMillsWithGap_of_inputs (X : GapInputs) : SuperYangMillsWithGap := gapRoot ⟨X⟩

end GapFromTarget
