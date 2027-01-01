import TargetReconstruction.FluxInputs.MeanOddBounds
import TargetReconstruction.FluxInputs.MeanOddExchange
import TargetReconstruction.FluxInputs.MeanOddSum

namespace TargetReconstruction.Flux
open Paper SectorIdentity MeanOdd
open scoped SchwartzMap

/-- The squared norm of an odd word averaged over a cubic lattice decays as the inverse volume. -/
theorem meanOddNode : MeanOddNode := by
  intro V _ _ o T W R k v e hv he
  obtain ⟨C,s,hC⟩ := uniform W R v
  refine ⟨2 * 9 ^ 3 * C ^ 2,s,fun Ω hΩ ρ hρ f hf n hn => ?_⟩
  have h : Ω = vac W := Subtype.ext hΩ
  rw [h, Submodule.norm_coe, Finset.prod_pow]
  let x := fun a : Site n => T.word (moved v f (center a)) (vac W)
  let y := fun a : Site n => T.word (dagger o (moved v f (center a))) (vac W)
  apply MeanOdd.normalize hn x C (∏ i, p s (f i))
  exact sum_bound hρ x y (fun _ _ hab => mixed W hv he hf hab (vac W))
    (fun a => hC f (center a))

end TargetReconstruction.Flux
