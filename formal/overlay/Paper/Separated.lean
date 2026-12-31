import Paper.Spectators

/-! # The field at a site with disjoint spectators

Before doing the site Gaussian integral use the plain bilinear of the
shifted gluino. The subtraction of six appears exactly once per insertion.
For a strength insertion no subtraction appears. -/

namespace Paper.Axial
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- The two target fields in the variables before the site Gaussian average. -/
def shiftedField (x : Lattice N) (U : GaugeField (N*2)) : Field → Grassmann N
  | .bilinear u => plainBilinear x u
  | .strength i j α => latticeField x U (.strength i j α)

lemma absent_field {x : Lattice N} (U : GaugeField (N*2)) (l : Field)
    {r : Component N} (e : r.1 ≠ x) :
    deriv (Sum.inl r) (subst shear (subst first (shiftedField x U l))) = 0 := by
  have g (s : Fin 4) (a : Fin 3) :
      deriv (Sum.inl r) (subst shear (subst first (gluino (x,s,a)))) = 0 := by
    rw [shifted_generator,map_add,absent_right,add_zero]
    have t := deriv_gen (Sum.inl r) (Sum.inl (x,s,a)) (1 : Grass (Component N ⊕ Component N))
    rw [one_mul,deriv_one,zero_mul,sub_zero,if_neg
      (fun q => e (congrArg Prod.fst (Sum.inl.inj q)))] at t
    exact t
  have gg (s t : Fin 4) (a : Fin 3) :
      deriv (Sum.inl r) (subst shear (subst first (gluino (x,s,a) * gluino (x,t,a)))) = 0 := by
    rw [map_mul (subst (first (n:=Component N))),map_mul (subst (shear (N:=N)))]
    exact absent_mul _ (g s a) (g t a)
  cases l with
  | bilinear u =>
    simp only [shiftedField,plainBilinear,map_sum,map_smul,gg,smul_zero,Finset.sum_const_zero]
  | strength i j s =>
    simp only [shiftedField,latticeField,map_sum,map_smul,g,smul_zero,Finset.sum_const_zero]

variable (L : Grass (Component N ⊕ Component N) →ₗ[ℂ] ℂ)
  (parts : ∀ Y q, L (Y * gen (Sum.inl q)) =
    ∑ r, onSpin chargeConj q r * L (deriv (Sum.inl r) Y))
  {x : Lattice N} {Y Z : Grass (Component N ⊕ Component N)}
  (y : ∀ r : Component N, r.1 = x → deriv (Sum.inl r) Y = 0)
  (z : ∀ r : Component N, r.1 = x → deriv (Sum.inl r) Z = 0)
include parts y z

/-- The contraction is independent of both spectators, even when
the vacuum coefficient of the physical gluino vanishes. -/
theorem insert_field (U : GaugeField (N*2)) (l : Field) :
    L (Y * subst shear (subst first (shiftedField x U l)) * Z) =
    L (Y * subst second (latticeField x U l) * Z) := by
  cases l with
  | strength i j s =>
    have single (a : Fin 3) := insert_single L parts y z (p:=(x,s,a)) rfl
    simp only [shiftedField,latticeField,map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,
      mul_smul_comm,smul_mul_assoc,single]
  | bilinear u =>
    have pair (s t : Fin 4) (a : Fin 3) :
        L (Y * subst shear (subst first (gluino (x,s,a) * gluino (x,t,a))) * Z) =
        L (Y * subst second (gluino (x,s,a) * gluino (x,t,a)) * Z) +
          chargeConj t s * L (Y*Z) := by
      rw [insert_pair L parts y z rfl rfl]
      simp [onSpin]
    have six' : (6 • (1 : Grassmann N)) = (6 : ℂ) • (1 : Grassmann N) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ]; norm_num
    simp only [shiftedField,plainBilinear,latticeField,six',map_sub,map_one,map_sum,map_smul,
      mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,mul_one,pair,
      smul_eq_mul,mul_add,Finset.sum_add_distrib]
    rw [sub_eq_add_neg]
    congr 1
    have c := congrArg (· * L (Y * Z)) (six u)
    simpa only [mul_smul_comm,mul_add,mul_one,← mul_assoc,← Finset.sum_mul,neg_mul] using c

/-- Arbitrary linear combinations of the two kinds of fields at this site. -/
theorem insert_row (U : GaugeField (N*2)) (v : Field → ℂ) :
    L (Y * subst shear (subst first (∑ l, v l • shiftedField x U l)) * Z) =
    L (Y * subst second (∑ l, v l • latticeField x U l) * Z) := by
  simp only [map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,insert_field L parts y z]

end
end Paper.Axial
