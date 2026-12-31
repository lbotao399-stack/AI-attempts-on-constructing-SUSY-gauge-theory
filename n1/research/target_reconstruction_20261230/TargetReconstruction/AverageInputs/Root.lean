import TargetReconstruction.AverageInputs.Charges
import TargetReconstruction.AverageInputs.Compose
import TargetReconstruction.Root

/-! # The target theorem from `AverageInputs`: the composition -/

namespace TargetReconstruction.Average
open Complex MeasureTheory Filter Paper Restrict
open scoped Topology InnerProductSpace ComplexConjugate

/-- One sector with one logarithmic pair, restricted to the target fields. -/
theorem target_of (hP : InteractionFromPair) {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V}
    {z y w : ℂ} {T : Theory V} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} (hw : w ≠ 0) (W : Wightman o T) (hu : T.Unique) (L : TargetLabels o o' j)
    (F : FieldLaws T j δ δstar z y w) (C : Charges o T j δ δstar z y Q Qstar) (h : LogarithmicPair (T.seen j)) (d : WickDefect (T.seen j)) :
    ∃ U : QuantumTheory, Compose.Good U ∧ Compose.Matches T j U := by
  have hΩ : ((⟨T.vacuum, W.vacuum_mem⟩ : T.domain) : T.H) = T.vacuum := rfl
  obtain ⟨U, i, R⟩ := exists_inclusion (o' := o') L.rot W hΩ
  have W' := R.wightman L.star L.rot W hΩ
  have wt := targetWightman o' L.target U W' (R.unique hΩ hu) (Target.antisymmetric R F)
  have e : ∀ {k : ℕ} (l : Fin k → Field) x, U.toTarget.continued l x = (T.seen j).continued l x := fun l x => R.continued (fun n => unit (l n)) x
  have eq {k : ℕ} (l : Fin k → Field) (f : (Fin k → Space) → ℂ) : U.toTarget.schwinger l f = (T.seen j).schwinger l f := by
    simp only [QuantumTheory.schwinger, e]
  refine ⟨U.toTarget, ⟨wt, hP _ wt ?_ ?_, Target.supersymmetry algebraNode R hΩ W W' hu hw L F C⟩, e⟩
  · unfold LogarithmicPair euclideanTwoPoint
    simp only [eq]
    exact h
  · unfold WickDefect
    simp only [eq]
    exact d

/-- The two estimates on the average give the target theorem, if they give the interaction in the sectors. -/
theorem rootFromAverage_of (hA : InteractionFromAverage) (hP : InteractionFromPair) : RootFromAverage := by
  rintro ⟨X⟩
  obtain ⟨T, hT, hr, hc, hn⟩ := reconstruction X.V X.o X.G X.euclidean
  obtain ⟨S, mS, P, F, hd⟩ := sectors X.V X.o T hT hr X.countable
  have key : ∀ᵐ s ∂P, ∃ U, Compose.Good U ∧ Compose.Matches (F s) X.j U := by
    filter_upwards [lawsNode X.V X.o X.o' X.G X.j X.d X.δ _ X.z X.y X.w T hT X.countable X.euclidean hc hn X.labels X.laws S P F hd,
      charges X T hT hr hc hn S P F hd, hA X.V X.o X.G X.j T hT hc X.interaction S P F hd] with s h1 ⟨Q, Qstar, h2⟩ h3
    exact target_of hP X.laws.w_ne (hd.wightman s) (hd.unique s) X.labels h1 h2 h3.1 h3.2
  obtain ⟨U, hu, hm⟩ := Compose.chooseFamily key
  obtain ⟨N, a, β, Z, hpos, ha, hperiod, hβ, hz, hlim⟩ := limitNode X.V X.G X.j X.c X.N X.a X.β X.Z X.limit
  refine ⟨X.c, N, a, β, Z, S, mS, P, U, X.limit.cutoff, hpos, ha, hperiod, hβ, hz, hd.prob, hu, ?_⟩
  intro k l f hf
  obtain ⟨hi, hav⟩ := Compose.average hc hd hm l f hf
  refine ⟨hi, ?_⟩
  rw [hav]
  exact hlim k l f hf

end TargetReconstruction.Average
