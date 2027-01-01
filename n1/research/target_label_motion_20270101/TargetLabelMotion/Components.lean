import TargetLabelMotion.Criterion

/-! The single shear can be checked on the two bilinears and the 24 ordered strength components. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V} {π : X.R →ₗ[ℂ] V}

def oriented : Field → Prop
  | .bilinear _ => True
  | .strength ρ σ _ => ρ < σ

instance : DecidablePred oriented := fun l => by cases l <;> unfold oriented <;> infer_instance

theorem count : Fintype.card {l : Field // oriented l} = 26 := by decide

theorem swapped (h : IsBare X mix ι) (hl : ∀ u, π (X.b u) = timed j u)
    (a : SL2) (ρ σ α : Fin 4) :
    j (covariance a (.strength ρ σ α)) = -j (covariance a (.strength σ ρ α)) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  apply kills h hl
  constructor
  · intro r
    simp [covariance]
  · intro μ ν β
    simp only [Pi.add_apply,covariance]
    ring

theorem ordered (h : IsBare X mix ι) (hl : ∀ u, π (X.b u) = timed j u)
    (a : ∀ l, oriented l → j (covariance (upper 1) l) = o.rot (upper 1,upper 1) (j (unit l))) :
    shearTest o j := by
  rintro (r | ⟨ρ,σ,α⟩)
  · exact a _ trivial
  rcases lt_trichotomy ρ σ with e | e | e
  · exact a _ e
  · subst σ
    have zero (v : V) (s : v = -v) : v = 0 := by
      apply (smul_eq_zero.mp (show (2 : ℂ) • v = 0 by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp s)).resolve_left
      norm_num
    rw [zero _ (swapped h hl _ ρ ρ α), zero _ (antisymmetric h hl ρ ρ α), map_zero]
  · rw [swapped h hl _ ρ σ α, antisymmetric h hl ρ σ α, map_neg, a (.strength σ ρ α) e]

end
end TargetLabelMotion

#print axioms TargetLabelMotion.count
#print axioms TargetLabelMotion.swapped
#print axioms TargetLabelMotion.ordered
