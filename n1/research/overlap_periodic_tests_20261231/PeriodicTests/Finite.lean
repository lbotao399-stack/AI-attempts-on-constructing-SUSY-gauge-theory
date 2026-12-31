import LatticeDag.Witness.Corr

/-! Continuity of a multilinear reading which depends only on finitely many continuous linear measurements. -/

noncomputable section
open Filter Topology Function GoT LatticeGap
open LatticeDag LatticeDag.ChargeWitness
namespace PeriodicTests

theorem split_surjection {E : Type*} [AddCommGroup E] [Module ℂ E]
    (J : Test →ₗ[ℂ] E) (h : LinearMap.range J = ⊤) :
    ∃ g : E →ₗ[ℂ] Test, J.comp g = LinearMap.id :=
  J.exists_rightInverse_of_surjective h

/-- An algebraic section on the attainable measurements suffices. No independence of the jets is necessary. -/
theorem section_on_image {S : Type*} (J : Test →ₗ[ℂ] (S → ℂ)) :
    ∃ L : (S → ℂ) →ₗ[ℂ] Test, ∀ f, J (L (J f)) = J f := by
  let P := LinearMap.range J
  obtain ⟨a, ha⟩ := split_surjection J.rangeRestrict J.range_rangeRestrict
  obtain ⟨b, hb⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  refine ⟨a.comp b, fun f => ?_⟩
  have bJ : b (J f) = J.rangeRestrict f := LinearMap.congr_fun hb (J.rangeRestrict f)
  rw [LinearMap.comp_apply, bJ]
  exact congrArg Subtype.val (LinearMap.congr_fun ha (J.rangeRestrict f))

theorem finite_continuous {S : Type*} [Fintype S] {k : ℕ} (J : Test →ₗ[ℂ] (S → ℂ))
    (hJ : Continuous J) (F : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (h : ∀ f g : Fin k → Test, (∀ j, J (f j) = J (g j)) → F f = F g) : Continuous F := by
  obtain ⟨L, hL⟩ := section_on_image J
  let G := F.compLinearMap (fun _ => L)
  have a : (F : (Fin k → Test) → ℂ) = fun f => G fun j => J (f j) :=
    funext fun f => h _ (fun j => L (J (f j))) fun j => (hL _).symm
  rw [a]
  exact (multi_continuous G).comp (continuous_pi fun j => hJ.comp (continuous_apply j))

end PeriodicTests

#print axioms PeriodicTests.split_surjection
#print axioms PeriodicTests.section_on_image
#print axioms PeriodicTests.finite_continuous
