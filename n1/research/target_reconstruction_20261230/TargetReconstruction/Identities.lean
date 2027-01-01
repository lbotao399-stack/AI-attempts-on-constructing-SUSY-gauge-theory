import TargetReconstruction.Identities.Continuity
import TargetReconstruction.Identities.Density
import TargetReconstruction.Identities.Separable

namespace TargetReconstruction
open MeasureTheory Filter SectorIdentity
open scoped InnerProductSpace
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [MeasurableSpace S]

/-- Averaging the vacuum values of all words transfers each continuous family of identities to almost every sector. -/
theorem identities_core (o : Ops V) (T : Theory V) (hT : Wightman o T)
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) (P : Measure S) (F : S → Theory V)
    (hw : ∀ s, Wightman o (F s)) (hr : ∀ s, Regular (F s))
    (hp : ∀ w : List (V × Test),
      Integrable (fun s => ⟪(F s).vacuum, (F s).word w ⟨(F s).vacuum,(hw s).vacuum_mem⟩⟫_ℂ) P ∧
      ∫ s, ⟪(F s).vacuum, (F s).word w ⟨(F s).vacuum,(hw s).vacuum_mem⟩⟫_ℂ ∂P =
        ⟪T.vacuum, T.word w ⟨T.vacuum,hT.vacuum_mem⟩⟫_ℂ) :
    ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (n : ℕ) (c : Fin n → ℂ) (m : Fin n → ℕ)
      (v : ∀ i, Fin (m i) → V) (f : ∀ i, Fin (m i) → X → Test), (∀ i j, Continuous (f i j)) →
      (∀ x (ψ : T.domain), ∑ i, c i • T.word (List.ofFn fun j => (v i j, f i j x)) ψ = 0) →
      ∀ᵐ s ∂P, ∀ x (ψ : (F s).domain), ∑ i, c i • (F s).word (List.ofFn fun j => (v i j, f i j x)) ψ = 0 := by
  intro X _ _ n c m v f hf hz
  obtain ⟨b, hb⟩ := hb
  letI := test_separable
  obtain ⟨D, cd, hd⟩ := TopologicalSpace.exists_countable_dense Test
  obtain ⟨A, ca, ha⟩ := TopologicalSpace.exists_countable_dense X
  haveI : Countable A := ca.to_subtype
  let w (x : X) (i : Fin n) : Word V := List.ofFn fun j => (v i j, f i j x)
  have hA : ∀ᵐ s ∂P, ∀ x : A, ∀ ψ, combo (F s) c (w x) ψ = 0 :=
    ae_all_iff.mpr fun x => fixed_identity hT hb cd hd hw hp c (w x) (hz x)
  filter_upwards [hA] with s hs
  intro x ψ
  have hc : Continuous fun y => combo (F s) c (w y) ψ :=
    continuous_finsetSum _ fun i _ =>
      (continuous_const (y := c i)).smul (continuous_word (hw s) (hr s) ψ (v i) (f i) (hf i))
  exact congrFun (Continuous.ext_on ha hc (continuous_const (y := (0 : (F s).domain)))
    (fun y hy => hs ⟨y,hy⟩ ψ)) x

/-- The length-one case gives the equation clause of a sector decomposition. -/
theorem equation_of (o : Ops V) (T : Theory V) (hT : Wightman o T)
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) (P : Measure S) (F : S → Theory V)
    (hw : ∀ s, Wightman o (F s)) (hr : ∀ s, Regular (F s))
    (hp : ∀ w : List (V × Test),
      Integrable (fun s => ⟪(F s).vacuum, (F s).word w ⟨(F s).vacuum,(hw s).vacuum_mem⟩⟫_ℂ) P ∧
      ∫ s, ⟪(F s).vacuum, (F s).word w ⟨(F s).vacuum,(hw s).vacuum_mem⟩⟫_ℂ ∂P =
        ⟪T.vacuum, T.word w ⟨T.vacuum,hT.vacuum_mem⟩⟫_ℂ) :
    ∀ (n : ℕ) (v : Fin n → V) (D : Fin n → Test →L[ℂ] Test), (∀ f ψ, ∑ i, T.field (v i) (D i f) ψ = 0) →
      ∀ᵐ s ∂P, ∀ f ψ, ∑ i, (F s).field (v i) (D i f) ψ = 0 := by
  intro n v D hz
  letI := test_separable
  have h := identities_core o T hT hb P F hw hr hp Test n (fun _ => 1) (fun _ => 1)
    (fun i _ => v i) (fun i _ => D i) (fun i _ => (D i).continuous)
  simpa only [List.ofFn_succ, List.ofFn_zero, Theory.word, List.foldr_cons, List.foldr_nil,
    one_smul] using h (by simpa [Theory.word, List.ofFn_succ] using hz)

/-- Taking the whole set of sectors in the partial average transfers all the stated identities. -/
theorem sectorIdentities : SectorIdentities := by
  intro V _ _ o T hT hb S _ P F h
  obtain ⟨Ω, -, hΩ, hp⟩ := h.part Set.univ MeasurableSet.univ
  apply identities_core o T hT hb P F h.wightman h.regular
  intro w
  simpa only [MeasureTheory.setIntegral_univ, hΩ rfl] using hp w

end
end TargetReconstruction
