import TargetReconstruction.Reconstruction.Nodes

/-! # `Reconstruction` from its nodes -/

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap LatticeDag.FieldNodes
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- What the donors give for one set of Euclidean functions. -/
def Built : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : TargetReconstruction.Ops V) (S : Schwinger V) (G : LatticeDag.FieldNodes.Points V), Axioms S G (oldOps o) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : PoincareRep H) (Ω : U.smooth)
      (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth) (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ), Old o U Ω φ W ∧
      (∀ k v (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) → W k v (euclid x) = G k x v) ∧ ∀ v ∈ null G, φ v = 0

theorem built_of (h1 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], WordSpace V) (h2 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], PoincareAction V)
    (h3 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], RealTimeFields V) (h4 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], CovariantCyclic V)
    (h5 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], TubeContinuation V) (h6 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], Swap V) : Built := by
  intro V _ _ o S G h
  obtain ⟨K⟩ := h1 V S G _ h
  obtain ⟨U, act, cone, vt, vl⟩ := h2 V S G _ h K
  obtain ⟨Ω, φ, qu, law, nul⟩ := h3 V S G _ h K U act
  obtain ⟨lor, cyc⟩ := h4 V S G _ h K U Ω φ act qu law
  obtain ⟨W, cont, eu⟩ := h5 V S G _ h K U Ω φ act qu law
  have sw := h6 V S G _ h K U Ω φ act qu law
  let T := raw K U Ω φ
  have pos : Positive ([] : Wd V) := ⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩
  have ref : LatticeDag.FieldNodes.Reflected (oldOps o) [] [] := List.Forall₂.nil
  have norm : ‖(Ω : K.H)‖ = 1 := by
    have e : ⟪K.cls [], K.cls []⟫_ℂ = 1 := (K.inner_cls [] [] [] pos pos ref).trans (h.points.empty _ _)
    rw [qu.vacuum]
    rw [inner_self_eq_norm_sq_to_K] at e
    have e' : ‖K.cls []‖ ^ 2 = 1 := by
      have := congrArg Complex.re e
      simpa [← ofReal_pow] using this
    nlinarith [norm_nonneg (K.cls [])]
  have vt' : ∀ x, T.U.trans x T.Ω = T.Ω := fun x => by change U.trans x Ω = Ω; rw [qu.vacuum, vt]
  have F : Fields T := { law with
    vacuum_norm := norm
    vacuum_trans := vt'
    cyclic := LocalCore.cyclic (T := T) ⟨vt', law.field_trans⟩ cyc }
  refine ⟨K.H, inferInstance, inferInstance, inferInstance, U, Ω, φ, W, ⟨F, cone, fun A => ?_, lor, ?_, ?_, cont, cyc⟩, eu, nul⟩
  · rw [qu.vacuum, vl]
  · intro v w f g sp e
    have := swap_ops F 1 (v, f) (w, g) fun l l' hl hl' => by
      rw [one_mul]; exact (sw l l' (v, f) (w, g) hl hl' sp).1 e
    simpa using this
  · intro v w f g sp e e'
    have := swap_ops F (-1) (v, f) (w, g) fun l l' hl hl' => by
      rw [neg_one_mul]; exact (sw l l' (v, f) (w, g) hl hl' sp).2 e e'
    refine this.trans (LinearMap.ext fun ψ => ?_)
    rw [LinearMap.smul_apply, LinearMap.neg_apply, neg_one_smul]

theorem null_point {V : Type} [AddCommGroup V] [Module ℂ V] {G : TargetReconstruction.Points V} {v : V} (h : IsNull G v) : v ∈ null (oldPoints G) :=
  fun k i w _ hx => h k i w _ (point_injective.comp hx)

/-- The theory of the donors satisfies the axioms in the types of `Paper.Target`. -/
theorem wightman_of (hC : ClosedCone) (hS : TubeShift) (hF : FullBoundary) (hT : TubeCoordinates)
    (hP : PoincareCoordinates) (hQ : FieldCoordinates) (hY : CyclicCoordinates) : ForOld Wightman := by
  intro V _ _ o H _ _ _ U Ω φ W old
  have P := hP V o H U Ω φ W old
  have F := hQ V o H U Ω φ W old
  have B := hT hS hF V o H U Ω φ W old
  refine { P, F with
    spectrum := ?_, analytic := B.analytic, boundary := fun v h => B.boundary v h P.vacuum_mem, cyclic := hY V o H U Ω φ W old _ }
  have c := hC H U old.spectrum
  have e : (fun a : Space => U.trans (toOld a)) = fun a => (new U Ω φ W).poincare a 1 := by
    funext a; ext ψ; simp [new]
  rw [e] at c; exact c

/-- **`Reconstruction` from its nodes.** -/
theorem reconstruction_of (h0 : ToAxioms) (hB : Built) (hW : ForOld Wightman) (hR : RegularCoordinates) (hE : EuclideanCoordinates) :
    Reconstruction := by
  intro V _ _ o G h
  obtain ⟨H, _, _, _, U, Ω, φ, W, old, eu, nul⟩ := hB V o _ _ (h0 V o G h)
  refine ⟨new U Ω φ W, hW V o H U Ω φ W old, hR V o H U Ω φ W old, hE V G W eu, fun v hv f => ?_⟩
  have e := nul v (null_point hv)
  change φ v (pull f) = 0
  rw [e]; rfl

end
end TargetReconstruction.Donor
