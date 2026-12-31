import SectorGap.DipolePanel

/-!
# The exact reflected pairing on labels

Use the orientation linear in the first argument. Only the limiting
form is Hermitian and positive in the proof below.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open GoT LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Split
namespace SectorGap.Dipole
open Point

abbrev Form := Label → Label → ℂ

def kernel (G : Points) (o : Ops) : Form :=
  fun V W => G 2 (axis (-1) 1) ![V,o.star W]

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem left (G : Points) (o : Ops) (V W X : Label) (z : ℂ) :
    kernel G o (V - z • W) X = kernel G o V X - z * kernel G o W X := by
  let b := (G 2 (axis (-1) 1)).toLinearMap ![V,o.star X] 0
  have e (U) : b U = kernel G o U X := by
    change G 2 _ (Function.update _ _ _) = _
    rw [update_head2]; rfl
  rw [← e,← e,← e,map_sub,map_smul,smul_eq_mul]

theorem hermitian (B : Built S G o M) (r : ReflectionClauses S G o) (V W : Label) :
    kernel G o W V = conj (kernel G o V W) := by
  obtain ⟨A,h⟩ := vectors B r
  have a (U X) : ⟪A (o.star U) (timePoint 1),A (o.star X) (timePoint 1)⟫_ℂ = kernel G o U X :=
    h U (o.star X) _ (by simp [timePoint])
  rw [← a,← a,inner_conj_symm]

theorem right (B : Built S G o M) (r : ReflectionClauses S G o) (V W X : Label) (z : ℂ) :
    kernel G o X (V - z • W) = kernel G o X V - conj z * kernel G o X W := by
  rw [hermitian B r (V - z • W) X,left,map_sub,map_mul,← hermitian B r,← hermitian B r]

theorem residual (B : Built S G o M) (r : ReflectionClauses S G o) (V W : Label) (z : ℂ) :
    (kernel G o (V - z • W) (V - z • W)).re = (kernel G o V V).re -
      2 * (conj z * kernel G o V W).re + Complex.normSq z * (kernel G o W W).re := by
  rw [left,right B r,right B r,hermitian B r V W]
  simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem positive (B : Built S G o M) (r : ReflectionClauses S G o) (V : Label) :
    0 ≤ (kernel G o V V).re := by
  change 0 ≤ (reading G o V).re
  obtain ⟨a,e⟩ := real_square B r V
  rw [e,Complex.ofReal_re]; exact sq_nonneg _

theorem at_zero (B : Built S G o M) (pt : PointClauses S G o) (rot : RotationClauses G o)
    (r : ReflectionClauses S G o) (tr : TranslationClause G) (V : Label) :
    (kernel G o V V).re = 0 ↔ M.read V = 0 := by
  change (reading G o V).re = 0 ↔ _
  rw [← LinearMap.mem_ker,B.ker,← zero_iff B pt rot r tr]
  obtain ⟨a,e⟩ := real_square B r V
  rw [e,Complex.ofReal_re,Complex.ofReal_eq_zero]

theorem right_zero (B : Built S G o M) (r : ReflectionClauses S G o)
    {W : Label} (h : M.read W = 0) (V : Label) : kernel G o V W = 0 := by
  have a : W ∈ null G := by rw [← B.ker,LinearMap.mem_ker,h]
  have k := a 2 0 ![W,o.star V] (axis (-1) 1) (AxisTest.apart (by norm_num))
  rw [update_head2] at k
  rw [hermitian B r W V,show kernel G o W V = 0 from k,map_zero]

end SectorGap.Dipole

#print axioms SectorGap.Dipole.left
#print axioms SectorGap.Dipole.hermitian
#print axioms SectorGap.Dipole.right
#print axioms SectorGap.Dipole.residual
#print axioms SectorGap.Dipole.positive
#print axioms SectorGap.Dipole.at_zero
#print axioms SectorGap.Dipole.right_zero
