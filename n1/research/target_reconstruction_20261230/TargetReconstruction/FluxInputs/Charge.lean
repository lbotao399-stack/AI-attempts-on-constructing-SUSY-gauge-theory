import TargetReconstruction.FluxInputs.Compose
import TargetReconstruction.WardInputs.Compose

/-! # The charge beside words in all labels

`SectorCurrents.charge` is the case of labels of the target. -/

namespace TargetReconstruction.Flux
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

omit [AddCommGroup V] [Module ℂ V] in
/-- A limit beside words applied to the vacuum holds on their span. -/
theorem limit_words {T : Theory V} (φ : T.H) (A : ℕ → T.domain →ₗ[ℂ] T.domain) (Q : T.domain →ₗ[ℂ] T.H)
    (h : ∀ w (Ω : T.domain), (Ω:T.H) = T.vacuum → Tendsto (fun R => ⟪φ, A R (T.word w Ω)⟫_ℂ) atTop (𝓝 ⟪φ, Q (T.word w Ω)⟫_ℂ)) :
    ∀ χ ∈ T.words Set.univ, Tendsto (fun R => ⟪φ, A R χ⟫_ℂ) atTop (𝓝 ⟪φ, Q χ⟫_ℂ) := by
  intro χ hχ
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hχ
  · rintro _ ⟨w, Ω, h1, _, rfl⟩
    exact h w Ω h1
  · simp
  · simpa [inner_add_right] using ha.add hb
  · simpa [inner_smul_right] using ha.const_mul c

/-- **The charges of a sector, with the limits beside words in all labels**, for the current and for its adjoint. `Q` and `Qstar` are those of `Charges`. -/
theorem charges_all (hS : SectorWard) (hW : Ward.RealWardNode) (hR : Ward.RealRotationNode) (X : FluxInputs) (w : WardLaws X.o X.G X.δ) (c : X.Currents) (a : FluxInputs.All X)
    (T : Theory X.V) (hT : Wightman X.o T) (rT : Regular T) (hc : Continues T X.G) (hn : ∀ v, IsNull X.G v → ∀ f, T.field v f = 0)
    (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V) (dec : Decomposes X.o T hT P F) :
    ∀ᵐ s ∂P, ∃ Q Qstar : Fin 2 → (F s).domain →ₗ[ℂ] (F s).H, Charges X.o (F s) X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y Q Qstar ∧
      ∀ α h, IsChargeSequence h → ∀ ψ ∈ (F s).words Set.univ, ∀ χ ∈ (F s).words Set.univ,
        Tendsto (fun R => ⟪(ψ : (F s).H), (F s).field (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : (F s).H), Q α χ⟫_ℂ) ∧
        Tendsto (fun R => ⟪(ψ : (F s).H), (F s).field (X.o.star (X.j (current X.z X.y 3 (Fin.castAdd 2 α)))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : (F s).H), Qstar α χ⟫_ℂ) := by
  filter_upwards [hS X.V X.o T hT rT X.countable S P F dec X.δ (fun α => hW X.V X.o X.G T hT hc (X.δ α) (w.ward α)) (hR X.V X.o X.G T hT hn X.δ w),
    c T hT rT hc hn S P F dec, a T hT rT hc S P F dec] with s h1 h2 h3
  obtain ⟨Q, Qstar, h4, h5⟩ := h1
  refine ⟨Q, Qstar, Ward.charges_of h4 h5 h2, fun α h hh ψ hψ χ hχ => ⟨?_, ?_⟩⟩
  · refine limit_words (ψ : (F s).H) (fun R => (F s).field _ (h R)) (Q α) (fun u Ω hΩ => ?_) χ hχ
    rw [(h5 α u Ω hΩ).1]
    exact (h3 α).charge h hh Ω hΩ ψ hψ u
  · refine limit_words (ψ : (F s).H) (fun R => (F s).field _ (h R)) (Qstar α) (fun u Ω hΩ => ?_) χ hχ
    rw [(h5 α u Ω hΩ).2]
    exact (h3 α).charge_star h hh Ω hΩ ψ hψ u

end
end TargetReconstruction.Flux
