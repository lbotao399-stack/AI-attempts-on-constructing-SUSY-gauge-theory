import TargetReconstruction.WardInputs.Nodes
import TargetReconstruction.Root.Laws

/-! # `SectorWard` and `InputsFromWard` from their nodes -/

namespace TargetReconstruction.Ward
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The covariance of the variations is a statement about labels with the field zero, so it passes to almost every sector. -/
theorem rotates_sector {o : Ops V} {T : Theory V} {hT : Wightman o T} {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}
    (dec : Decomposes o T hT P F) (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) {δ : Fin 2 → V →ₗ[ℂ] V} (h : Rotates o T δ) :
    ∀ᵐ s ∂P, Rotates o (F s) δ := by
  obtain ⟨b, hb⟩ := hb
  have eqn (U : Theory V) (hU : Wightman o U) (A B : SL2) (α : Fin 2) (v : V) (f : Test) :
      Laws.op hU f (o.rot (A,B) (δ α v) - ∑ β, (A⁻¹).val α β • δ β (o.rot (A,B) v)) =
        U.field (o.rot (A,B) (δ α v)) f - ∑ β, (A⁻¹).val α β • U.field (δ β (o.rot (A,B) v)) f := by
    rw [map_sub, map_sum]
    simp only [map_smul]
    rfl
  filter_upwards [Laws.kernel dec hb] with s hs A B hAB α v f
  exact sub_eq_zero.mp ((eqn _ (dec.wightman s) A B α v f).symm.trans (hs _ (fun g => by rw [eqn T hT, h A B hAB α v g, sub_self]) f))

/-- **`SectorWard` from its nodes.** -/
theorem sectorWard_of (hI : InvariantNode) (hM : MeanNode) (hO : OrthogonalNode) (hV : VanishNode) (hA : AdjointNode) (hQ : OperatorNode) : SectorWard := by
  intro V _ _ o T hT rT hb S _ P F dec δ h1 h2
  have h3 := hO hM V o T hT (hI V o T hT rT hb) δ h1 h2
  filter_upwards [ae_all_iff.mpr fun α => hV V o T hT hb S P F dec (δ α) (h3 α), rotates_sector dec hb h2] with s h4 h5
  exact hQ hA V o (F s) (dec.wightman s) δ h4 h5

omit [AddCommGroup V] [Module ℂ V] in
/-- A linear identity on words with labels in `M` extends to their span. -/
theorem words_induction {T : Theory V} {M : Set V} {p : T.domain → Prop} (hw : ∀ w (Ω : T.domain), (Ω:T.H) = T.vacuum → (∀ e ∈ w, e.1 ∈ M) → p (T.word w Ω))
    (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (c : ℂ) x, p x → p (c • x)) : ∀ χ ∈ T.words M, p χ := by
  intro χ h
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨w, Ω, h1, h2, rfl⟩ := h; exact hw w Ω h1 h2
  | zero => exact h0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hs c x hx

omit [AddCommGroup V] [Module ℂ V] in
/-- A linear map whose values on words are close to a subspace has all values on their span close to it. -/
theorem near_span {T : Theory V} {M : Set V} (Q : T.domain →ₗ[ℂ] T.H)
    (h : ∀ w (Ω : T.domain), (Ω:T.H) = T.vacuum → (∀ e ∈ w, e.1 ∈ M) → ∀ s > 0, ∃ χ ∈ T.words M, ‖Q (T.word w Ω) - χ‖ < s) :
    ∀ ψ ∈ T.words M, ∀ s > 0, ∃ χ ∈ T.words M, ‖Q ψ - χ‖ < s := by
  let K := (T.words M).map T.domain.subtype
  have e (x : T.H) : (∀ s > 0, ∃ χ ∈ T.words M, ‖x - χ‖ < s) ↔ x ∈ K.topologicalClosure := by
    change _ ↔ x ∈ closure (K : Set T.H)
    rw [Metric.mem_closure_iff]
    constructor
    · intro h s hs
      obtain ⟨χ, h1, h2⟩ := h s hs
      exact ⟨χ, ⟨χ, h1, rfl⟩, by rwa [dist_eq_norm]⟩
    · intro h s hs
      obtain ⟨_, ⟨χ, h1, rfl⟩, h2⟩ := h s hs
      exact ⟨χ, h1, by rwa [dist_eq_norm] at h2⟩
  intro ψ hψ
  refine (e _).mpr (words_induction (p := fun ψ => Q ψ ∈ K.topologicalClosure) (fun w Ω h1 h2 => (e _).mp (h w Ω h1 h2)) ?_ ?_ ?_ ψ hψ)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The charges of a sector with the limits of the currents. -/
theorem charges_of {o : Ops V} {T : Theory V} {j : (Field → ℂ) →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V} {z y : ℂ} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    (hQ : WordCharges o T δ (fun α => o.adjointVariation (δ α)) Q Qstar)
    (e : ∀ α w (Ω : T.domain), (Ω:T.H) = T.vacuum → Q α (T.word w Ω) = T.vary o (δ α) w Ω ∧ Qstar α (T.word w Ω) = T.vary o (o.adjointVariation (δ α)) w Ω)
    (c : SectorCurrents o T j δ z y) : Charges o T j δ (fun α => o.adjointVariation (δ α)) z y Q Qstar where
  adjoint := hQ.adjoint
  variation := hQ.variation
  variation_star := hQ.variation_star
  covariant := hQ.covariant
  charge α h hh ψ hψ := by
    refine words_induction (fun w Ω h1 h2 => ?_) ?_ ?_ ?_
    · rw [(e α w Ω h1).1]; exact c.charge α h hh Ω h1 ψ hψ w h2
    · simp
    · intro x y hx hy
      simpa only [map_add, Submodule.coe_add, inner_add_right] using hx.add hy
    · intro k x hx
      simpa only [map_smul, Submodule.coe_smul, inner_smul_right] using hx.const_mul k
  inside α ψ hψ s hs :=
    ⟨near_span (Q α) (fun w Ω h1 h2 t ht => by rw [(e α w Ω h1).1]; exact (c.inside α Ω h1 w h2 t ht).1) ψ hψ s hs,
      near_span (Qstar α) (fun w Ω h1 h2 t ht => by rw [(e α w Ω h1).2]; exact (c.inside α Ω h1 w h2 t ht).2) ψ hψ s hs⟩

/-- **`InputsFromWard` from `SectorWard`** and the passage from Euclidean points to real time. -/
theorem inputsFromWard_of (hS : SectorWard) (hW : RealWardNode) (hR : RealRotationNode) : InputsFromWard := by
  intro X T hT rT hc hn S _ P F dec
  filter_upwards [hS X.V X.o T hT rT X.countable S P F dec X.δ (fun α => hW X.V X.o X.G T hT hc (X.δ α) (X.ward.ward α))
    (hR X.V X.o X.G T hT hn X.δ X.ward), X.currents T hT rT hc hn S P F dec] with s h1 h2
  obtain ⟨Q, Qstar, h3, h4⟩ := h1
  exact ⟨Q, Qstar, charges_of h3 h4 h2⟩

end
end TargetReconstruction.Ward
