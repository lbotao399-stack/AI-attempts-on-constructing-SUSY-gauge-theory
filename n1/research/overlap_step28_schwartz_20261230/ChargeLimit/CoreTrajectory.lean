import ChargeLimit.CoreDifferentiable

/-! A strong solution on a single generator domain is the
unitary orbit. This uses only word tests at time zero. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}
namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable {μ : Fin 4}
include V b p

theorem trajectory (μ : Fin 4) (f g : ℝ → C.H)
    (hf : ∀ r, HasDerivAt f (I • g r) r)
    (hg : ∀ r, Linked C (q.lower μ) (f r) (g r)) (r : ℝ) :
    f r = V.orbit μ (f 0) r := by
  let R := V.full.unitary (r • basis μ)
  apply R.symm.injective
  apply C.words.total.eq_of_inner_right ℂ
  intro x
  let a := Gaps.Expression.lower b.built μ
  have hd (s : ℝ) : HasDerivAt (fun t => ⟪V.orbit μ (C.eval x) t,f t⟫_ℂ) 0 s := by
    have he := (V.orbit_derivative b p (a.linked_word b p C x) s).inner ℂ (hf s)
    have hg' := (V.linked_generator b p _ _ _).mp (hg s)
    have hx' := (V.linked_generator b p _ _ _).mp
      (V.translates b p (a.linked_word b p C x) (s • basis μ))
    have hc := hx'.inner ℂ hg'
    have hu : (fun t => ⟪V.orbit μ (V.orbit μ (C.eval x) s) t,V.orbit μ (f s) t⟫_ℂ) =
        fun _ => ⟪V.orbit μ (C.eval x) s,f s⟫_ℂ :=
      funext fun t => (V.full.unitary (t • basis μ)).inner_map_map _ _
    unfold orbit at hu hc he
    rw [hu] at hc
    have hz := hc.unique (hasDerivAt_const (0:ℝ) _)
    simp only [zero_smul,V.full.zero] at hz
    rw [hz] at he
    exact he
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) r 0
  rw [show V.orbit μ (C.eval x) 0 = C.eval x by simp [orbit,V.full.zero]] at hh
  change ⟪C.eval x,R.symm (f r)⟫_ℂ = ⟪C.eval x,R.symm (R (f 0))⟫_ℂ
  rw [R.symm_apply_apply,← R.inner_map_map (C.eval x) (R.symm _),R.apply_symm_apply]
  exact hh

end Evolution
end ChargeLimit.Heat
