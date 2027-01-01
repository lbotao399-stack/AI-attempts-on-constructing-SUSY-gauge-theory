import GapAverage.Square.Nodes
import GapAverage.Frames.Basic
import TargetReconstruction.WickClause.Tube

open GapFromTarget.Dictionary
open TargetReconstruction (unit)
open TargetReconstruction.Wick (tube_zero)
open scoped InnerProductSpace

namespace GapAverage.Square
open GapAverage.Frames

private theorem pull_surjective : Function.Surjective pull := by
  intro f
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pt.toContinuousLinearEquiv f
  refine ⟨h, SchwartzMap.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := pt.surjective x
  exact pull_apply h y

/-- If the real-time bilinear pair vanishes, its continuation vanishes throughout the tube. -/
theorem pairNode : PairNode := by
  rintro V _ _ o j d δ δstar N F K hF hr ⟨fr⟩ h
  let v := fun _ : Fin 2 => j (unit (.bilinear true))
  refine tube_zero (hF.analytic v) ?_
  intro f _
  have b := (hF.boundary v f).2
  have hw : ⟪F.vacuum, F.word (List.ofFn fun i => (v i, f i)) ⟨F.vacuum, hF.vacuum_mem⟩⟫_ℂ = 0 := by
    obtain ⟨a, ha⟩ := pull_surjective (f 0)
    obtain ⟨b, hb⟩ := pull_surjective (f 1)
    have hz := h a b
    rw [fr.φ, vacuum_e fr hF hr, field_e, field_e, inner_e, ha, hb] at hz
    exact hz
  rw [hw] at b
  exact b

end GapAverage.Square
