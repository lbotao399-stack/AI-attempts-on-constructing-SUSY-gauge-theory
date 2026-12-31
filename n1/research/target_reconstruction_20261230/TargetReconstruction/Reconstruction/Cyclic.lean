import TargetReconstruction.Reconstruction.Nodes
import TargetReconstruction.Reconstruction.Coordinates

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section


/-- Transport a test function from the donor coordinates. -/
def unpull (h : GoT.Test) : TargetReconstruction.Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toOld.toContinuousLinearEquiv h

/-- Transporting a test function and pulling it back gives the original function. -/
@[simp] theorem pull_unpull (h : GoT.Test) : pull (unpull h) = h := by
  ext x
  change h (toOld (toOld.symm x)) = h x
  rw [toOld.apply_symm_apply]

/-- Compact support is preserved by the coordinate homeomorphism. -/
theorem unpull_compact {h : GoT.Test} (hh : HasCompactSupport h) : HasCompactSupport (unpull h) :=
  hh.comp_homeomorph toOld.toHomeomorph

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H) (Ω : U.smooth)
  (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
  (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ)

/-- A donor word acts as the target word with each test function transported. -/
theorem word_unpull (l : List (V × GoT.Test)) :
    (new U Ω φ W).word (l.map fun e => (e.1, unpull e.2)) Ω =
      (l.map fun e => φ e.1 e.2).prod Ω := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih]
    change φ e.1 (pull (unpull e.2)) _ = φ e.1 e.2 _
    rw [pull_unpull]
    rfl

/-- Local vectors belong to the span of target words with compact supports. -/
theorem localVectors_le_words (o : TargetReconstruction.Ops V) :
    (plain o U Ω φ).localVectors ≤
      Submodule.span ℂ {χ : U.smooth | ∃ w : List (V × TargetReconstruction.Test),
        (∀ e ∈ w, HasCompactSupport e.2) ∧ χ = (new U Ω φ W).word w Ω} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hl, rfl⟩
  refine Submodule.subset_span ⟨l.map fun e => (e.1, unpull e.2), ?_, (word_unpull U Ω φ W l).symm⟩
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact unpull_compact (hl p hp)

/-- Totality of the donor local vectors gives cyclicity for the transported fields. -/
theorem cyclicCoordinates : CyclicCoordinates := by
  intro V _ _ o H _ _ _ U Ω φ W h m
  let S := Submodule.span ℂ {ψ : H | ∃ w, ψ = ((new U Ω φ W).word w Ω).val}
  apply Dense.mono _ h.total
  rintro _ ⟨χ, hχ, rfl⟩
  change χ ∈ S.comap U.smooth.subtype
  have incl : Submodule.span ℂ {χ : U.smooth | ∃ w : List (V × TargetReconstruction.Test),
      (∀ e ∈ w, HasCompactSupport e.2) ∧ χ = (new U Ω φ W).word w Ω} ≤ S.comap U.smooth.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, _, rfl⟩
    exact Submodule.subset_span ⟨w, rfl⟩
  exact incl (localVectors_le_words U Ω φ W o hχ)

end
end TargetReconstruction.Donor

