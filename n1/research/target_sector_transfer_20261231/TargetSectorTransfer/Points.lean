import TargetSectorTransfer.Equivalence
import TargetReconstruction.WardInputs.Real

/-! From separated Euclidean identities to smooth supercharges of the average. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- Adjoint labels are used only through their smeared fields. -/
abbrev dual (o : Ops V) (δ : Fin 2 → Module.End ℂ V) (α : Fin 2) : Module.End ℂ V :=
  o.adjointVariation (δ α)

/-- Only the derivative and the two bracket laws of the full label data are needed here. -/
structure PointBrackets (o : Ops V) (G : Points V) (d : Fin 4 → Module.End ℂ V)
    (δ : Fin 2 → Module.End ℂ V) : Prop where
  derivative : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
    HasDerivAt (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single μ 1))
      (Function.update u i v)) (G k x (Function.update u i (d μ v))) 0
  mixed : ∀ α β v, IsNull G (mix δ (dual o δ) α β v -
    (2:ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v)
  pure : ∀ α β v, IsNull G (mix δ δ α β v)

variable {G : Points V} {d : Fin 4 → Module.End ℂ V}

/-- A pointwise null label gives the mixed law with the correct Wick factors. -/
theorem point_mixed (H : Euclidean o G) (W : Wightman o T) (K : Continues T G)
    (N : ∀ v, IsNull G v → ∀ f, T.field v f = 0)
    (B : PointBrackets o G d δ) (α β : Fin 2) (v : V) (f : Test) :
    T.field (mix δ (dual o δ) α β v) f = T.field v (diffOp α β f) := by
  have hd (μ : Fin 4) (u : V) : Laws.op W f (d μ u) =
      (if μ = 3 then I else -1 : ℂ) • Laws.op W (Laws.partialTest μ f) u :=
    derivative V o G T H W K μ u _ (B.derivative μ u) f _ (fun _ => rfl)
  have he (a : V) (h : IsNull G a) : Laws.op W f a = 0 := N a h f
  have e := he _ (B.mixed α β v)
  rw [map_sub, map_smul, Laws.translation W f (fun μ => Laws.partialTest μ f) hd v
    (fun μ => sigma μ α β), smul_smul, sub_eq_zero] at e
  refine e.trans ?_
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  exact (smear_eq W α β v f x).symm

/-- No uniqueness, integral formula for currents, or charge operator is assumed. -/
theorem from_points (H : Euclidean o G) (W : Wightman o T) (R : Regular T)
    (K : Continues T G) (N : ∀ v, IsNull G v → ∀ f, T.field v f = 0)
    (B : PointBrackets o G d δ) (L : WardLaws o G δ) :
    ∃ Q Qstar, ChargeLaws o T δ (dual o δ) Q Qstar := by
  apply sufficient W R
  exact ⟨fun α => Ward.realWardNode V o G T W K _ (L.ward α),
    Ward.realRotationNode V o G T W N δ L, fun _ _ _ => rfl,
    point_mixed H W K N B, fun α β v => N _ (B.pure α β v)⟩

theorem of_labels {j : (Field → ℂ) →ₗ[ℂ] V} {z y w : ℂ}
    (B : LabelLaws G j d δ (dual o δ) z y w) : PointBrackets o G d δ :=
  ⟨B.derivative, B.algebra, B.algebra_zero⟩

end
end TargetReconstruction.SectorTransfer
