import MagneticShift

/-! Clock and shift basis for an exact finite Weyl pair. -/
set_option autoImplicit false
set_option maxRecDepth 4200
noncomputable section
open YM.CF Matrix
open Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem plane_isometry (U : Op I) (hU : U ∈ unitary (Op I)) (x y : I → ℂ) :
    star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show Uᴴ * U = 1 from hU.1,Matrix.one_mulVec]

theorem plane_orbit (U V : Op I) (q z : ℂ) (w : I → ℂ)
    (comm : U*V = q • (V*U)) (e : U *ᵥ w = z • w) (k : ℕ) :
    U *ᵥ (V ^ k *ᵥ w) = (q ^ k * z) • (V ^ k *ᵥ w) := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    rw [pow_succ' V,← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,comm,
      Matrix.smul_mulVec,← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,smul_smul,
      ← mul_assoc,pow_succ' q]

theorem plane_seed [Nonempty I] (U V : Op I) (q : ℂ) (hU : U ∈ unitary (Op I))
    (hV : V ∈ unitary (Op I)) (comm : U*V = q • (V*U))
    (cyc : U ^ (n+1) = 1) (prim : IsPrimitiveRoot q (n+1)) :
    ∃ w : I → ℂ, U *ᵥ w = w ∧ star w ⬝ᵥ w = 1 := by
  obtain ⟨B,z,h⟩ := normal_diag U (hU.1.trans hU.2.symm)
  let i := Classical.arbitrary I
  let v := B.val.col i
  have norm : star v ⬝ᵥ v = 1 := by
    have e : (B.valᴴ * B.val) i i = 1 := by rw [show B.valᴴ * B.val = 1 from B.property.1,
      Matrix.one_apply_eq]
    exact e
  have e : U *ᵥ v = z i • v := by
    have rep : U * B.val = B.val * diagonal z := by
      rw [h,mul_assoc,B.property.1,mul_one]
    ext j
    change (U * B.val) j i = z i * B.val j i
    rw [rep,mul_diagonal,mul_comm]
  have roots : z i ^ (n+1) = 1 := by
    have p (k : ℕ) : U ^ k *ᵥ v = z i ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' U,← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,e,smul_smul,pow_succ]
    have ht := congrArg (fun u => star v ⬝ᵥ u) (p (n+1))
    simp only [cyc,Matrix.one_mulVec,dotProduct_smul,norm,smul_eq_mul,mul_one] at ht
    exact ht.symm
  obtain ⟨k,_,hk⟩ := prim.eq_pow_of_pow_eq_one (show (z i)⁻¹ ^ (n+1) = 1 by rw [inv_pow,roots,inv_one])
  have ne : z i ≠ 0 := fun h0 => by simp [h0] at roots
  refine ⟨V^k *ᵥ v,?_,(plane_isometry _ (pow_mem hV k) _ _).trans norm⟩
  rw [plane_orbit _ _ _ _ _ comm e, hk,inv_mul_cancel₀ ne,one_smul]

theorem plane_orthogonal (U : Op I) (hU : U ∈ unitary (Op I)) (a b : ℂ)
    (x y : I → ℂ) (hx : U *ᵥ x = a • x) (hy : U *ᵥ y = b • y)
    (norm : star x ⬝ᵥ x = 1) (ne : a ≠ b) : star x ⬝ᵥ y = 0 := by
  have self := plane_isometry _ hU x x
  have pair := plane_isometry _ hU x y
  simp only [hx,hy,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,norm,
    mul_one,← mul_assoc] at self pair
  by_contra h
  have he : b * star a = 1 := mul_right_cancel₀ h (pair.trans (one_mul _).symm)
  exact ne (mul_right_cancel₀ (right_ne_zero_of_mul (self.symm ▸ one_ne_zero)) (self.trans he.symm))

def clockD (n : ℕ) (q : ℂ) : Op (Fin (n+1)) := diagonal (fun i => q ^ i.val)

/-- Column j is e_(j+1), including the last-to-first edge. -/
def cycleS (n : ℕ) : Op (Fin (n+1)) :=
  Matrix.of (fun i j => if j+1=i then 1 else 0)

theorem weyl_clock (U V : Op (Fin (n+1))) (q : ℂ)
    (hU : U ∈ unitary (Op _)) (hV : V ∈ unitary (Op _))
    (comm : U*V = q • (V*U)) (uc : U ^ (n+1) = 1) (vc : V ^ (n+1) = 1)
    (prim : IsPrimitiveRoot q (n+1)) :
    ∃ B : UNI (Fin (n+1)), U * B.val = B.val * clockD n q ∧ V * B.val = B.val * cycleS n := by
  obtain ⟨w,e,norm⟩ := plane_seed U V q hU hV comm uc prim
  let v (i : Fin (n+1)) := V ^ i.val *ᵥ w
  let W : Op (Fin (n+1)) := Matrix.of fun i j => v j i
  have eig (i : Fin (n+1)) : U *ᵥ v i = q ^ i.val • v i := by
    simpa only [mul_one] using plane_orbit U V q 1 w comm (by rw [e,one_smul]) i.val
  have size (i : Fin (n+1)) : star (v i) ⬝ᵥ v i = 1 :=
    (plane_isometry _ (pow_mem hV i.val) _ _).trans norm
  have hw : W ∈ unitary (Op (Fin (n+1))) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    change star (v i) ⬝ᵥ v j = _
    rw [Matrix.one_apply]
    split
    · subst j
      exact size i
    · rename_i h
      exact plane_orthogonal U hU _ _ _ _ (eig i) (eig j) (size i)
        (fun he => h (Fin.ext (prim.pow_inj i.isLt j.isLt he)))
  have cyc (j : Fin (n+1)) : V *ᵥ v j = v (j+1) := by
    unfold v
    rw [mulVec_mulVec,← pow_succ',Fin.val_add_one]
    split
    · subst j
      rw [Fin.val_last,vc,pow_zero]
    rfl
  refine ⟨⟨W,hw⟩,?_,?_⟩
  · change U * W = W * clockD n q
    ext i j
    rw [clockD,mul_diagonal,mul_comm]
    exact congrFun (eig j) i
  change V * W = W * cycleS n
  ext i j
  change (V *ᵥ v j) i = _
  rw [cyc]
  simp [Matrix.mul_apply,cycleS,W]

theorem plane_primitive (m : ℕ) (h : m ≠ 0) :
    IsPrimitiveRoot (cartanPhase (Real.pi / m) (0,0)) m := by
  have p := (Complex.isPrimitiveRoot_exp m h).inv
  rw [← Complex.exp_neg] at p
  have phase : cartanPhase (Real.pi / m) (0,0) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (m:ℂ))) := by
    simp [cartanPhase]
    congr 1
    ring
  rw [phase]
  exact p

def planeL (U V : Op I) : Op I :=
  1 - (1/2 : ℝ) • (U + star U) + (1 - (1/2 : ℝ) • (V + star V))

theorem clock_laplacian (U V : Op (Fin (n+1)))
    (hU : U ∈ unitary (Op _)) (hV : V ∈ unitary (Op _))
    (comm : U*V = cartanPhase (Real.pi / ((n+1 : ℕ) : ℝ)) (0,0) • (V*U))
    (uc : U ^ (n+1) = 1) (vc : V ^ (n+1) = 1) :
    let q := cartanPhase (Real.pi / ((n+1 : ℕ) : ℝ)) (0,0)
    ∃ B : UNI (Fin (n+1)), star B.val * U * B.val = clockD n q ∧
      star B.val * V * B.val = cycleS n ∧
      star B.val * planeL U V * B.val = planeL (clockD n q) (cycleS n) := by
  intro q
  obtain ⟨B,e,f⟩ := weyl_clock U V q hU hV comm uc vc (plane_primitive _ (Nat.succ_ne_zero n))
  have hu : star B.val * U * B.val = clockD n q := by
    rw [mul_assoc,e,← mul_assoc,B.property.1,one_mul]
  have hv : star B.val * V * B.val = cycleS n := by
    rw [mul_assoc,f,← mul_assoc,B.property.1,one_mul]
  have est (A : Op (Fin (n+1))) :
      star B.val * star A * B.val = star (star B.val * A * B.val) := by
    rw [star_mul,star_mul,star_star,mul_assoc]
  refine ⟨B,hu,hv,?_⟩
  simp only [planeL,mul_add,add_mul,mul_sub,sub_mul,Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc,mul_one,B.property.1,est,hu,hv]

#print axioms plane_isometry
#print axioms plane_orbit
#print axioms plane_seed
#print axioms plane_orthogonal
#print axioms weyl_clock
#print axioms plane_primitive
#print axioms clock_laplacian
end Actual1655.EvenFlux
