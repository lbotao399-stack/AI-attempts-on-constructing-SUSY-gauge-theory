import StressClaim
import Components

/-!
# Parity of the axial current and spin components
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem from_bispinors {V W : Fin 4 → T.L}
    (e : ∀ b c, T.bi V b c = T.bi W b c) : V = W := by
  have h : ∀ b c, ∑ μ, tm μ b c • (V μ - W μ) = 0 := by
    intro b c
    simp only [smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (e b c)
  exact funext fun μ => sub_eq_zero.mp (components (X := fun ν => V ν - W ν) h μ)

theorem even_R (s : Seed T) (μ : Fin 4) : T.par (T.R μ) = T.R μ := by
  have eq : (fun ν => T.par (T.R ν)) = T.R := by
    apply from_bispinors
    intro a b
    have g : T.par (T.bi T.R a b) = T.bi T.R a b := by
      rw [Theory.par, s.R_vector]
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
    simpa only [Theory.bi,map_sum,map_smul] using g
  exact congrFun eq μ

#print axioms LocalStress.from_bispinors
#print axioms LocalStress.even_R
end LocalStress
