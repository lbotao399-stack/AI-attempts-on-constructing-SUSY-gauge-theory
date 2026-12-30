import OsClock

/-!
# Norm continuity after one unit of Euclidean regularization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

theorem clock_cfc_continuous (a : IsSelfAdjoint A) :
    Continuous (fun t => cfc (clock t) A) := by
  let f : C(ℝ × spectrum ℂ A, ℂ) :=
    ⟨fun z => clock z.1 z.2.val,
      clock_joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have e : (fun t => cfc (clock t) A) = (cfcHom (R := ℂ) a.isStarNormal) ∘ f.curry := by
    funext t
    rw [cfc_apply _ A a.isStarNormal (clock_continuous t).continuousOn]
    rfl
  rw [e]
  exact (cfcHom_continuous (R := ℂ) a.isStarNormal).comp f.curry.continuous

#print axioms OsReflection.clock_cfc_continuous
end OsReflection
