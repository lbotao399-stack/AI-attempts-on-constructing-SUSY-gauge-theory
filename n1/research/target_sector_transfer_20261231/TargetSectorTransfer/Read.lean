import TargetSectorTransfer.Reflect
import TargetSectorTransfer.Criteria

/-! Recover the five conditions on the mixture from laws on individual sectors. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

variable {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V} {W : Wightman o T}

/-- Averages require no choice of a measurable family of unbounded operators. -/
theorem read (dec : Decomposes o T W P F)
    (h : ∀ᵐ s ∂P, Criteria o (F s) δ δstar) : Criteria o T δ δstar where
  ward α := read_ward dec _ (h.mono fun _ e => e.ward α)
  rotation := read_rotations dec (h.mono fun _ e => e.rotation)
  star α v f := fields dec _ _ _ _ (h.mono fun _ e => e.star α v f)
  mixed α β v f := fields dec _ _ _ _ (h.mono fun _ e => e.mixed α β v f)
  pure α β v f := zero_field dec _ _ (h.mono fun _ e => e.pure α β v f)

end
end TargetReconstruction.SectorTransfer
