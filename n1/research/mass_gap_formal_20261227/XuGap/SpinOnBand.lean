import XuGap.SpinBound

/-!
# Compression of a real supercharge and its first variation

The input projection is applied once for the anticommutator. The
left projection is used only in passing to a transfer restriction.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Real
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {P : ℝ → H →L[ℂ] H} {E K r : ℝ}
  (S : Superalgebra D) (z : ℂ) (p : EnergyCut (S.P 0) P) (he : 0 < E) (hr : 0 < r)

include p he in
theorem Superalgebra.spin_preserve {x : D} (hx : P E x = (x : H)) :
    P E (S.spin z x) = (S.spin z x : H) := by
  have h := S.preserve p he.le hx
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,LinearMap.add_apply,
    LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul,
    (h 0).1,(h 0).2,(h 1).1,(h 1).2]

theorem Superalgebra.spin_core (x : D) : p.core he.le (S.spin z x) = S.spin z (p.core he.le x) := by
  apply ext_inner_left ℂ
  intro y
  have h : p.core he.le (S.spin z (p.core he.le y)) = S.spin z (p.core he.le y) :=
    Subtype.ext (S.spin_preserve z p he (p.core_fixed he.le y))
  have a (u v : D) : ⟪u,p.core he.le v⟫_ℂ = ⟪p.core he.le u,v⟫_ℂ :=
    (p.hermitian _ he.le u v).symm
  have hx : p.core he.le (S.spin z (p.core he.le x)) = S.spin z (p.core he.le x) :=
    Subtype.ext (S.spin_preserve z p he (p.core_fixed he.le x))
  calc
    _ = ⟪S.spin z (p.core he.le y),x⟫_ℂ := by rw [a,S.spin_hermitian z]
    _ = ⟪S.spin z (p.core he.le y),p.core he.le x⟫_ℂ := by rw [a,h]
    _ = ⟪y,S.spin z (p.core he.le x)⟫_ℂ := by rw [S.spin_hermitian z,← a,hx]

include hr in
theorem Superalgebra.scaled_band (x : H) :
    ‖(↑(√r) : ℂ) • (S.spin z (p.core he.le x) : H)‖ ≤ spinCost z * √(r*E) * ‖x‖ := by
  have h := S.scaled_spin z (p.core he.le x) (p.core he.le x) le_rfl hr
    (mul_nonneg hr.le he.le) (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (p.low _ he.le _ (p.core_fixed he.le x)) hr.le)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg r),Submodule.norm_coe]
  exact h.trans (mul_le_mul_of_nonneg_left (p.core_contract he.le x)
    (mul_nonneg (spinCost_nonneg _) (sqrt_nonneg _)))

def Superalgebra.scaledRealCut : H →L[ℂ] H :=
  ((↑(√r) : ℂ) • (D.subtype.comp ((S.spin z).comp (p.core he.le)))).mkContinuous
    (spinCost z * √(r*E)) (S.scaled_band z p he hr)

theorem Superalgebra.realCut_bound :
    ‖S.scaledRealCut z p he hr‖ ≤ spinCost z * √(r*E) :=
  (S.scaledRealCut z p he hr).opNorm_le_bound (mul_nonneg (spinCost_nonneg _) (sqrt_nonneg _))
    (S.scaled_band z p he hr)

theorem Superalgebra.realCut_square (x : H) :
    (S.scaledRealCut z p he hr * S.scaledRealCut z p he hr) x =
      ((2:ℂ) * r) • (S.spinP z (p.core he.le x) : H) := by
  have h : p.core he.le (S.spin z (p.core he.le x)) = S.spin z (p.core he.le x) :=
    Subtype.ext (S.spin_preserve z p he (p.core_fixed he.le x))
  change S.scaledRealCut z p he hr ((↑(√r) : ℂ) • (S.spin z (p.core he.le x) : H)) = _
  rw [map_smul]
  change (↑(√r) : ℂ) • (↑(√r) : ℂ) •
    (S.spin z (p.core he.le (S.spin z (p.core he.le x))) : H) = _
  rw [h,← Module.End.mul_apply,S.spin_square,LinearMap.smul_apply,Submodule.coe_smul,
    smul_smul,← sq,← Complex.ofReal_pow,Real.sq_sqrt hr.le,smul_smul,mul_comm]

def compressed (P : H →L[ℂ] H) (A : H →L[ℂ] H) := P * A * P

theorem Superalgebra.realCut_diff (A : H →L[ℂ] H) (a : Module.End ℂ D)
    (ha : ∀ x : D, A x = a x) (v : H) :
    (S.scaledRealCut z p he hr * compressed (P E) A - compressed (P E) A * S.scaledRealCut z p he hr) v =
    P E ((↑(√r) : ℂ) • (oddDiff (S.spin z) a (p.core he.le v) : H)) := by
  let x := p.core he.le v
  have hx : P E (S.spin z x) = S.spin z x := S.spin_preserve z p he (p.core_fixed he.le v)
  have hc : ∀ w : H, p.core he.le (P E w) = p.core he.le w :=
    fun w => Subtype.ext (p.idem _ he.le w)
  change (↑(√r) : ℂ) • (S.spin z (p.core he.le (P E (A x))) : H) -
    P E (A (P E ((↑(√r) : ℂ) • (S.spin z x : H)))) =
    P E ((↑(√r) : ℂ) • (oddDiff (S.spin z) a x : H))
  rw [hc,ha,← S.spin_core z p he,map_smul,hx,map_smul,ha,map_smul,
    oddDiff_apply,Submodule.coe_sub,map_smul,map_sub,smul_sub]
  rfl

#print axioms XuGap.Superalgebra.spin_preserve
#print axioms XuGap.Superalgebra.spin_core
#print axioms XuGap.Superalgebra.scaled_band
#print axioms XuGap.Superalgebra.realCut_bound
#print axioms XuGap.Superalgebra.realCut_square
#print axioms XuGap.Superalgebra.realCut_diff

end XuGap
