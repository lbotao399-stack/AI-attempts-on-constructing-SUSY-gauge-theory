import OddDerivative

/-!
# Directional derivatives of tests at a spacelike pair
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance
open scoped GoT.LineDeriv

theorem expand_line (e : E4) (g : Test) :
    ∂_{e} g = ∑ μ : Fin 4, (e μ : ℂ) • dt μ g := by
  have c : ∑ μ : Fin 4, e μ • (EuclideanSpace.single μ 1 : E4) = e := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four, EuclideanSpace.single_apply]
  ext x
  change fderiv ℝ g x e = _
  conv_lhs => rw [← c, map_sum]
  simp only [Fin.sum_univ_four, map_smul, SchwartzMap.add_apply, SchwartzMap.smul_apply, dt_apply,
    Complex.coe_smul]

theorem odd_dt (s : Seed T) (d : Data T) (V W : T.L) (f g : Test)
    (h : Spacelike f g) (p : T.par V = -V) (q : T.par W = -W) (μ : Fin 4) :
    T.field V f * T.field W (dt μ g) + T.field W (dt μ g) * T.field V f = 0 := by
  have z := odd_der s d V W f g h p q μ
  rw [base_dt s] at z
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add] at z
  exact (smul_eq_zero.mp z).resolve_left (by split_ifs <;> simp)

theorem odd_line (s : Seed T) (d : Data T) (V W : T.L) (f g : Test)
    (h : Spacelike f g) (p : T.par V = -V) (q : T.par W = -W) (e : E4) :
    T.field V f * T.field W (∂_{e} g) + T.field W (∂_{e} g) * T.field V f = 0 := by
  rw [expand_line]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, odd_dt s d V W f g h p q, smul_zero]

#print axioms OddLocal.expand_line
#print axioms OddLocal.odd_dt
#print axioms OddLocal.odd_line
end OddLocal
