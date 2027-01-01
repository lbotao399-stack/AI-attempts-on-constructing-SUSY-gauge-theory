import TargetReconstruction.Root.TargetFields
import TargetReconstruction.Interaction

/-! # Restricting one vacuum sector to the target fields -/

namespace TargetReconstruction.Target
open Complex Filter Paper Restrict
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V}
  {T : Theory V} {Ω : T.domain} {U : Theory (Field → ℂ)} {i : U.H →ₗᵢ[ℂ] T.H}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}

/-- The transformation of the pulled charges follows by applying the inclusion. -/
lemma covariant (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum)
    (C : Charges o T j δ δstar z y Q Qstar) (a : Space) (A : SL2) (α : Fin 2)
    (ψ χ : U.domain) (h : U.poincare a A ψ = χ) :
    U.poincare a A (pull R (Q α) ψ) = ∑ β, (A⁻¹).val α β • pull R (Q β) χ := by
  apply i.injective
  rw [R.poincare, (pull_charges R hΩ C α ψ).1, map_sum]
  have e : T.poincare a A (R.up ψ) = R.up χ :=
    (R.poincare a A ψ).symm.trans (congrArg i h)
  refine (C.covariant a A α _ (up_all R hΩ ψ) _ e).trans ?_
  exact Finset.sum_congr rfl fun β _ => by rw [map_smul, (pull_charges R hΩ C β χ).1]

/-- The restricted charges satisfy all the clauses of supersymmetry on the common domain. -/
lemma supersymmetry (alg : AlgebraNode) (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum)
    (W : Wightman o T) (W' : Wightman o' U) (hu : T.Unique) (hw : w ≠ 0)
    (L : TargetLabels o o' j) (F : FieldLaws T j δ δstar z y w) (C : Charges o T j δ δstar z y Q Qstar) :
    Nonempty (Supersymmetry U.toTarget) := by
  obtain ⟨vac, mixed, same⟩ := alg V o j δ δstar z y w T Q Qstar W hu F C
  have q := fun α ψ => (pull_charges R hΩ C α ψ).1
  have qs := fun α ψ => (pull_charges R hΩ C α ψ).2
  refine ⟨{
    Q := fun α => pull R (Q α)
    Qstar := fun α => pull R (Qstar α)
    adjoint := ?_
    algebra := ?_
    algebra_zero := ?_
    vacuum := ?_
    covariant := covariant R hΩ C
    z := z
    y := y
    conserved := conserved R W' F
    charge := charge R hΩ W' C
    w := w
    w_ne := hw
    transformation := transformation R hΩ W' L F C }⟩
  · change ∀ α (ψ χ : U.domain),
      ⟪pull R (Qstar α) ψ, (χ : U.H)⟫_ℂ = ⟪(ψ : U.H), pull R (Q α) χ⟫_ℂ
    intro α ψ χ
    rw [← i.inner_map_map, ← i.inner_map_map _ (pull R (Q α) χ), qs, q]
    exact C.adjoint α _ (up_all R hΩ ψ) _ (up_all R hΩ χ)
  · change ∀ α β (ψ χ : U.domain),
      ⟪pull R (Qstar α) ψ, pull R (Qstar β) χ⟫_ℂ + ⟪pull R (Q β) ψ, pull R (Q α) χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ : U.H), U.momentum μ χ⟫_ℂ
    intro α β ψ χ
    simp only [← i.inner_map_map, qs, q, momentum R W']
    exact mixed α β _ (up_all R hΩ ψ) _ (up_all R hΩ χ)
  · change ∀ α β (ψ χ : U.domain),
      ⟪pull R (Qstar α) ψ, pull R (Q β) χ⟫_ℂ + ⟪pull R (Qstar β) ψ, pull R (Q α) χ⟫_ℂ = 0
    intro α β ψ χ
    simp only [← i.inner_map_map, qs, q]
    exact same α β _ (up_all R hΩ ψ) _ (up_all R hΩ χ)
  · intro α x hx
    have e : (R.up x : T.H) = T.vacuum :=
      (congrArg i hx).trans (R.vacuum.trans hΩ)
    obtain ⟨h, h'⟩ := vac α _ e
    exact ⟨i.injective ((q α x).trans (h.trans (map_zero i).symm)),
      i.injective ((qs α x).trans (h'.trans (map_zero i).symm))⟩

/-- Equality of continued correlations transfers both Euclidean witnesses of interaction. -/
lemma interacting {X Y : QuantumTheory}
    (e : ∀ {k : ℕ} (l : Fin k → Field) x, X.continued l x = Y.continued l x)
    (W : IsWightman X) (h : LogarithmicTwoPoint Y) (d : WickDefect Y) : Interacting X := by
  have eq {k : ℕ} (l : Fin k → Field) (f : (Fin k → Space) → ℂ) : X.schwinger l f = Y.schwinger l f := by
    simp only [QuantumTheory.schwinger, e]
  apply interactionFromEuclidean X W
  · unfold LogarithmicTwoPoint euclideanTwoPoint
    simp only [eq]
    exact h
  · unfold WickDefect
    simp only [eq]
    exact d

end
end TargetReconstruction.Target

namespace TargetReconstruction
open Paper Restrict

/-- Restricting a vacuum sector with the charge algebra gives the interacting supersymmetric target. -/
theorem targetNode_of : AlgebraNode → TargetNode := by
  intro alg V _ _ o o' j δ δstar z y w T Q Qstar hw W hu L F C h d
  have hΩ : ((⟨T.vacuum, W.vacuum_mem⟩ : T.domain) : T.H) = T.vacuum := rfl
  obtain ⟨U, i, R⟩ := exists_inclusion (o' := o') L.rot W hΩ
  have W' := R.wightman L.star L.rot W hΩ
  have wt := targetWightman o' L.target U W' (R.unique hΩ hu) (Target.antisymmetric R F)
  have e : ∀ {k : ℕ} (l : Fin k → Field) x, U.toTarget.continued l x = (T.seen j).continued l x :=
    fun l x => R.continued (fun n => unit (l n)) x
  exact ⟨U.toTarget, wt, Target.interacting e wt h d,
    Target.supersymmetry alg R hΩ W W' hu hw L F C, e⟩

end TargetReconstruction
