import Recon.Proof.ShellTools

/-!
# The node `Integral`: the bracket is the integral of the shell, in each coordinate

Each coordinate of the shell is `dcut` times functions that are smooth away from `0`, so the shell is continuous with compact support.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- A coordinate of the shell. -/
theorem shell_coord (g : MvPolynomial (Fin 2) ℂ) (a b n : ℕ) (v : E a) (w : E b) (ℓ : E n →ₗ[ℂ] ℂ) (u : E4) : ℓ (shell g a b n u v w) =
    dcut 0 u * (g.eval (z u) * (ℓ ∘ₗ pr n) (ope n u (Q 1 (inc a v)) (inc b w))) - dcut 1 u *
        (g.eval (z u) * (ℓ ∘ₗ pr n) (ope n u (Q 0 (inc a v)) (inc b w))) := by
  change ℓ (g.eval (z u) • pr n (dcut 0 u • ope n u (Q 1 (inc a v)) (inc b w) - dcut 1 u • ope n u (Q 0 (inc a v)) (inc b w))) = _
  simp only [map_smul, map_sub, smul_eq_mul, LinearMap.comp_apply]; ring

theorem int_cpt {F : Type*} [NormedAddCommGroup F] {f : E4 → F} (h : Continuous f) (far : ∀ u, 4 < ‖u‖ → f u = 0) : Integrable f volume :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E4) 4) fun u hu => far u (by simpa using hu))

theorem int_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E4 → F} (i : Integrable f volume) (T : F →L[ℂ] ℂ) :
    Integrable (fun u => T (f u)) volume ∧ T (∫ u, f u) = ∫ u, T (f u) := ⟨T.integrable_comp i, (T.integral_comp_comm i).symm⟩

section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

/-- A map into a space of finite dimension is continuous if its coordinates are. -/
theorem cont_coord {f : E4 → Z} (h : ∀ ℓ : Z →ₗ[ℂ] ℂ, Continuous fun u => ℓ (f u)) : Continuous f := by
  let b := Module.finBasis ℂ Z
  have e : f = fun u => ∑ i, b.coord i (f u) • b i := funext fun u => (b.sum_repr (f u)).symm
  rw [e]
  exact continuous_finset_sum _ fun i _ => (h (b.coord i)).smul continuous_const

/-- A family of bilinear maps with values in the continuous maps. -/
def clm (S : E4 → X →ₗ[ℂ] Y →ₗ[ℂ] Z) (u : E4) : X →L[ℂ] Y →L[ℂ] Z :=
  ((LinearMap.toContinuousLinearMap.toLinearMap : (Y →ₗ[ℂ] Z) →ₗ[ℂ] Y →L[ℂ] Z) ∘ₗ S u).toContinuousLinearMap

theorem clm_int (S : E4 → X →ₗ[ℂ] Y →ₗ[ℂ] Z) (co : ∀ v w (ℓ : Z →ₗ[ℂ] ℂ), Continuous fun u => ℓ (S u v w)) (far : ∀ u, 4 < ‖u‖ → S u = 0) :
    Integrable (clm S) volume := by
  have h : Continuous (clm S) := continuous_clm_apply.2 fun v => continuous_clm_apply.2 fun w => cont_coord (co v w)
  refine int_cpt (F := X →L[ℂ] Y →L[ℂ] Z) h fun u hu => ?_
  have e : S u = 0 := far u hu
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  change S u v w = 0
  rw [e]; rfl

/-- A coordinate, as a functional on the continuous bilinear maps. -/
def crd (v : X) (w : Y) (ℓ : Z →ₗ[ℂ] ℂ) : (X →L[ℂ] Y →L[ℂ] Z) →L[ℂ] ℂ :=
  (LinearMap.toContinuousLinearMap ℓ).comp ((ContinuousLinearMap.apply ℂ Z w).comp (ContinuousLinearMap.apply ℂ (Y →L[ℂ] Z) v))
omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem crd_apply (v : X) (w : Y) (ℓ : Z →ₗ[ℂ] ℂ) (L : X →L[ℂ] Y →L[ℂ] Z) : crd v w ℓ L = ℓ (L v w) := rfl

theorem intg_coord (S : E4 → X →ₗ[ℂ] Y →ₗ[ℂ] Z) (co : ∀ v w (ℓ : Z →ₗ[ℂ] ℂ), Continuous fun u => ℓ (S u v w))
    (far : ∀ u, 4 < ‖u‖ → S u = 0) (v : X) (w : Y) (ℓ : Z →ₗ[ℂ] ℂ) :
    Integrable (fun u => ℓ (S u v w)) volume ∧ ℓ ((∫ u, clm S u) v w) = ∫ u, ℓ (S u v w) := by
  have i := int_comp (F := X →L[ℂ] Y →L[ℂ] Z) (clm_int S co far) (crd v w ℓ)
  exact i
end

theorem integral (sh : Shape) (C : Cut) : Integral := by
  intro g a b n v w ℓ
  refine intg_coord (shell g a b n) (fun v w ℓ => ?_) (fun u h => ?_) v w ℓ
  · have sm (α : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => g.eval (z u) * (ℓ ∘ₗ pr n) (ope n u (Q α (inc a v)) (inc b w))) {0}ᶜ :=
      (eval_smooth g).1.contDiffOn.mul (sh _ _ _ _)
    simp only [shell_coord]
    exact (dcut_mul_smooth C 0 (sm 1)).continuous.sub (dcut_mul_smooth C 1 (sm 0)).continuous
  · refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    change g.eval (z u) • pr n (dcut 0 u • ope n u (Q 1 (inc a v)) (inc b w) - dcut 1 u • ope n u (Q 0 (inc a v)) (inc b w)) = 0
    rw [dcut_far C 0 h, dcut_far C 1 h, zero_smul, zero_smul, sub_zero, map_zero, smul_zero]

example : Shape → Cut → Integral := integral

end Recon.Free
#print axioms Recon.Free.integral
