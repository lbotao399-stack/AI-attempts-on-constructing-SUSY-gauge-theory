-- SPDX-License-Identifier: Apache-2.0
import YM.Nonperturbative.HeadlineSpec
import YM.OPE.Splitting.Basis
import YM.UVNext.FREE_STRESS_CERTIFICATE.Size

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Function Set Table OPE
open scoped BigOperators

variable {G : Gauge} {C : Family G} {S : Table C.book} {p : Extraction.Order}

/-- The actual filtered degree-four space on the common witness. -/
theorem physical_degree_four_rank (F : Spec.Final C p S) (hg : G.Simple) :
    Module.finrank ℂ (S.Field 4) = 22 := by
  obtain ⟨_, compare⟩ := F.phase.transport.comparator
  obtain ⟨equiv, _, _⟩ := compare 4
  exact equiv.finrank_eq.trans (UVNext.FreeStress.four_size _ hg)

/-- Twenty-two actual separated exterior replies determine the value
of every linear observer on every physical field of degree at most four. -/
theorem physical_degree_four_calibration (F : Spec.Final C p S) (hg : G.Simple) :
    ∃ words : Fin 22 → Exterior C.book,
      ∀ target : Module.Dual ℂ (S.Field 4), ∃ c : Fin 22 → ℂ,
        ∀ field : S.Field 4, target field =
          ∑ i : Fin 22, c i * S.spectra 4 field (words i) := by
  classical
  let read (w : Exterior C.book) : Module.Dual ℂ (S.Field 4) :=
    (LinearMap.proj w : (Exterior C.book → ℂ) →ₗ[ℂ] ℂ).comp (S.spectra 4)
  have spanning : Submodule.span ℂ (range read) = ⊤ := by
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.range_eq_top.mpr (reachReads (S := S) 4)
  have card : Module.finrank ℂ (Submodule.span ℂ (range read)) = 22 := by
    rw [spanning, finrank_top, Subspace.dual_finrank_eq]
    exact physical_degree_four_rank F hg
  have chosen := Submodule.exists_fun_fin_finrank_span_eq ℂ (range read)
  rw [card, spanning] at chosen
  obtain ⟨f, hf, hspan, hind⟩ := chosen
  choose words hw using hf
  let basis := Module.Basis.mk hind hspan.ge
  refine ⟨words, fun target => ⟨fun i => basis.repr target i, fun field => ?_⟩⟩
  have eval := congrArg (fun l : Module.Dual ℂ (S.Field 4) => l field)
    (basis.sum_repr target)
  simpa [basis, ← hw, read, LinearMap.sum_apply] using eval.symm

end YM.OctoberReview
#print axioms YM.OctoberReview.physical_degree_four_rank
#print axioms YM.OctoberReview.physical_degree_four_calibration
