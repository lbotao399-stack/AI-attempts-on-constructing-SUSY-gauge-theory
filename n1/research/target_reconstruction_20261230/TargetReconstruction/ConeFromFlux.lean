import TargetReconstruction.Cone.Assembly

/-! # `ConeFromFlux` -/

namespace TargetReconstruction
open Cone Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}

/-- **Step 19 (b) without rotations.** The Ward identity and the forward cone from the flux around one field, with the right angles only. -/
theorem coneFromFlux : ConeFromFlux := by
  intro V _ _ o o' j d δ z y w G h t l f
  obtain ⟨h1, h2⟩ := all h t l f
  refine ⟨smearConeNode V o G h h1, fun α k u x hx => ?_⟩
  rw [← wardSum_ofFn]
  exact h2 _ (by simpa [Apart, places, List.map_ofFn, Function.comp_def, List.nodup_ofFn] using hx) _ ⟨α, .inl rfl⟩

end
end TargetReconstruction
