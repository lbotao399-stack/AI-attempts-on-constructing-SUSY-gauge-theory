import TargetReconstruction.Root.Nodes
import TargetReconstruction.Restriction

/-! # The target domain and the restrictions of the charges -/

namespace TargetReconstruction.Target
open Complex Filter Paper Restrict
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V}
  {T : Theory V} {Ω : T.domain} {U : Theory (Field → ℂ)} {i : U.H →ₗᵢ[ℂ] T.H}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}

/-- Every word with labels in the range lifts to a word of target labels. -/
lemma lift_word (w : Word V) (h : ∀ e ∈ w, e.1 ∈ Set.range j) :
    ∃ u, push j u = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons e w ih =>
    obtain ⟨v, hv⟩ := h e List.mem_cons_self
    obtain ⟨u, hu⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨(v, e.2) :: u, congrArg₂ List.cons (Prod.ext hv rfl) hu⟩

/-- The span in the Hilbert space is the image of the word span in the common domain. -/
lemma core_eq (hΩ : (Ω : T.H) = T.vacuum) :
    core j T Ω = (T.words (Set.range j)).map T.domain.subtype := by
  unfold Theory.words core
  rw [Submodule.map_span]
  refine congrArg (Submodule.span ℂ) (Set.ext fun x => ?_)
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨push j u, Ω, hΩ, ?_, rfl⟩, rfl⟩
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact ⟨a.1, rfl⟩
  · rintro ⟨_, ⟨w, Ω', hΩ', hw, rfl⟩, rfl⟩
    obtain rfl : Ω' = Ω := Subtype.ext (hΩ'.trans hΩ.symm)
    obtain ⟨u, rfl⟩ := lift_word w hw
    exact ⟨u, rfl⟩

variable (R : Inclusion j T Ω U i)

/-- The inclusion takes each domain vector into the span of the target words. -/
lemma up_words (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum) (ψ : U.domain) :
    R.up ψ ∈ T.words (Set.range j) := by
  have h := (R.domain ψ).mp ψ.property
  rw [core_eq hΩ] at h
  obtain ⟨χ, hχ, e⟩ := h
  exact (show χ = R.up ψ from Subtype.ext e) ▸ hχ

/-- The embedded vectors also belong to the span on which the charge algebra holds. -/
lemma up_all (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum) (ψ : U.domain) :
    R.up ψ ∈ T.words Set.univ := by
  refine Submodule.span_mono ?_ (up_words R hΩ ψ)
  rintro _ ⟨w, x, hx, _, rfl⟩
  exact ⟨w, x, hx, fun _ _ => trivial, rfl⟩

/-- A norm limit of target words lies in the closed range of the inclusion. -/
lemma in_range (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum) (x : T.H)
    (h : ∀ s > 0, ∃ χ ∈ T.words (Set.range j), ‖x - χ‖ < s) : x ∈ Set.range i := by
  rw [← i.isometry.isClosedEmbedding.isClosed_range.closure_eq]
  refine Metric.mem_closure_iff.mpr fun s hs => ?_
  obtain ⟨χ, hχ, e⟩ := h s hs
  refine ⟨χ, R.range _ ?_, by rwa [dist_eq_norm]⟩
  rw [core_eq hΩ]
  exact ⟨χ, hχ, rfl⟩

/-- Pull an operator back to the small domain using the adjoint of the inclusion. -/
def pull (R : Inclusion j T Ω U i) (q : T.domain →ₗ[ℂ] T.H) : U.domain →ₗ[ℂ] U.H :=
  let up : U.domain →ₗ[ℂ] T.domain :=
    { toFun := R.up
      map_add' := fun _ _ => Subtype.ext (map_add i _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul i _ _) }
  (ContinuousLinearMap.adjoint i.toContinuousLinearMap).toLinearMap.comp (q.comp up)

/-- The pulled operator has the prescribed image whenever its value lies in the range. -/
lemma pull_eq (R : Inclusion j T Ω U i) (q : T.domain →ₗ[ℂ] T.H) (ψ : U.domain)
    (h : q (R.up ψ) ∈ Set.range i) : i (pull R q ψ) = q (R.up ψ) := by
  change i (ContinuousLinearMap.adjoint i.toContinuousLinearMap (q (R.up ψ))) = _
  obtain ⟨x, hx⟩ := h
  rw [← hx, Restrict.adjoint_apply]

/-- Both charges preserve the restricted Hilbert space on the target domain. -/
lemma pull_charges (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum)
    (C : Charges o T j δ δstar z y Q Qstar) (α : Fin 2) (ψ : U.domain) :
    i (pull R (Q α) ψ) = Q α (R.up ψ) ∧ i (pull R (Qstar α) ψ) = Qstar α (R.up ψ) := by
  have h := C.inside α _ (up_words R hΩ ψ)
  exact ⟨pull_eq R _ _ (in_range R hΩ _ fun s hs => (h s hs).1),
    pull_eq R _ _ (in_range R hΩ _ fun s hs => (h s hs).2)⟩

/-- Differentiation of the translation intertwining identity gives the momentum identity. -/
lemma momentum (R : Inclusion j T Ω U i) (W : Wightman o' U) (μ : Fin 4) (ψ : U.domain) :
    i (U.momentum μ ψ) = T.momentum μ (R.up ψ) := by
  let L := i.toContinuousLinearMap.restrictScalars ℝ
  have d := (L.hasFDerivAt.comp_hasDerivAt 0 (W.momentum_domain μ ψ ψ.property).hasDerivAt).deriv
  have e : (L ∘ fun t : ℝ => U.poincare (t • EuclideanSpace.single μ 1) 1 ψ) =
      fun t : ℝ => T.poincare (t • EuclideanSpace.single μ 1) 1 (R.up ψ) :=
    funext fun _ => R.poincare _ _ _
  rw [e] at d
  unfold Theory.momentum
  rw [map_smul, d]
  rfl

end
end TargetReconstruction.Target
