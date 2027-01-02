import Paper.TargetTests

/-! Poincaré-transformed Schwartz tests exist for every spin group
element in the target conventions. Polarization of the invariant
quadratic form proves invertibility of the Lorentz map. -/
namespace Paper
open Matrix
open scoped SchwartzMap
noncomputable section

theorem lorentz_cross (x y : Space) :
    lorentzForm (x+y:Space).ofLp (x+y:Space).ofLp =
      lorentzForm x x + lorentzForm y y + 2 * lorentzForm x y := by
  unfold lorentzForm
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WithLp.ofLp_add,Pi.add_apply]
  ring

theorem lorentz_injective (A : SpecialLinearGroup (Fin 2) ℂ) :
    Function.Injective (toEuclideanLin (lorentz A)) := by
  let L := toEuclideanLin (lorentz A)
  have hq (x : Space) : lorentzForm (L x) (L x) = lorentzForm x x :=
    test_lorentz_form A x.ofLp
  have hb (x y : Space) : lorentzForm (L x) (L y) = lorentzForm x y := by
    have h := hq (x+y)
    rw [map_add,lorentz_cross,lorentz_cross,hq,hq] at h
    linarith
  intro x y he
  change L x = L y at he
  ext i
  have hm : metric i ≠ 0 := by unfold metric; split <;> norm_num
  have hp : lorentzForm x (EuclideanSpace.single i 1) =
      lorentzForm y (EuclideanSpace.single i 1) := by rw [← hb,← hb y,he]
  simpa [lorentzForm,PiLp.single_apply,hm] using hp

def lorentzEquiv (A : SpecialLinearGroup (Fin 2) ℂ) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofBijective (toEuclideanLin (lorentz A))
    ⟨lorentz_injective A,LinearMap.injective_iff_surjective.mp
      (lorentz_injective A)⟩).toContinuousLinearEquiv

def poincareSmear (a : Space) (A : SpecialLinearGroup (Fin 2) ℂ)
    (f : 𝓢(Space,ℂ)) : 𝓢(Space,ℂ) :=
  SchwartzMap.compSubConstCLM ℂ a
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzEquiv A).symm f)

theorem poincareSmear_apply (a : Space) (A : SpecialLinearGroup (Fin 2) ℂ)
    (f : 𝓢(Space,ℂ)) (x : Space) :
    poincareSmear a A f (a + WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) = f x := by
  change f ((lorentzEquiv A).symm ((a + lorentzEquiv A x) - a)) = f x
  rw [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]

end
end Paper
