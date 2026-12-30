import FormAnti
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

variable (W : WilsonFrame I) (i j : Axis)

def planeC := 1-W.lap i

theorem gamma_cos : Commute (W.gamma i) (planeC W j) :=
  (Commute.one_right _).sub_right (W.spin_lap i j)

theorem spin_product :
    topU W i * planeJ W i j * topV W j = Complex.I •
    ((W.gamma i * W.gamma j) * (planeC W i * planeC W j)
      - W.gamma i * (planeC W i * W.diff j)
      + W.gamma j * (W.diff i * planeC W j) - W.diff i * W.diff j) := by
  have f : topU W i * (W.gamma i * W.gamma j) =
      W.gamma i * W.gamma j * planeC W i + W.gamma j * W.diff i := by
    change (planeC W i + W.gamma i * W.diff i) * _ = _
    rw [add_mul,((gamma_cos W i i).mul_left (gamma_cos W j i)).symm.eq,
      ← mul_assoc,mul_assoc (W.gamma i) (W.diff i),← (W.spin_diff i i).eq,
      ← mul_assoc,W.gammaSq,one_mul,← (W.spin_diff j i).eq]
  have g : W.gamma i * W.gamma j * planeC W i * (W.gamma j * W.diff j) =
      W.gamma i * (planeC W i * W.diff j) := by
    rw [← mul_assoc,mul_assoc (W.gamma i * W.gamma j),← (gamma_cos W j i).eq,
      ← mul_assoc,mul_assoc (W.gamma i),W.gammaSq,mul_one,mul_assoc]
  have k : W.gamma j * W.diff i * (W.gamma j * W.diff j) = W.diff i * W.diff j := by
    rw [← mul_assoc,mul_assoc (W.gamma j),← (W.spin_diff j i).eq,← mul_assoc,
      W.gammaSq,one_mul]
  rw [planeJ,Matrix.mul_smul,Matrix.smul_mul,f,show topV W j =
      planeC W j - W.gamma j * W.diff j from rfl,add_mul,mul_sub,mul_sub,g,k,
      mul_assoc (W.gamma i * W.gamma j),mul_assoc (W.gamma j)]
  congr 1
  abel

def planeK :=
  W.gamma i * W.gamma j * (planeC W i * planeC W j + planeC W j * planeC W i)
    - W.gamma i * (planeC W i * W.diff j + W.diff j * planeC W i)
    + W.gamma j * (W.diff i * planeC W j + planeC W j * W.diff i)

theorem spin_hermitian (ne : i ≠ j) :
    hermPart (topU W i * planeJ W i j * topV W j) =
      (1/2:ℝ) • (Complex.I • (planeK W i j - (W.diff i * W.diff j - W.diff j * W.diff i))) := by
  have inv : planeJ W i j = -planeJ W j i := by
    rw [planeJ,planeJ,W.cliff i j ne,smul_neg]
  have e : star (topU W i * planeJ W i j * topV W j) =
      -(topU W j * planeJ W j i * topV W i) := by
    rw [star_mul,star_mul,topU_star,topV_star,planeJ_star W i j ne,inv,
      neg_mul,mul_neg,mul_assoc]
  rw [hermPart,e,spin_product,spin_product,W.cliff j i ne.symm,neg_mul,← smul_neg,
    ← smul_add,planeK]
  simp only [mul_add]
  congr 2
  abel

theorem spin_terms (ne : i ≠ j) :
    star (W.inc i) * W.inc j + star (W.inc j) * W.inc i =
      W.lap i * W.lap j + W.lap j * W.lap i +
      (W.gamma i * (W.diff i * planeC W j - planeC W j * W.diff i)
       - W.gamma j * (planeC W i * W.diff j - W.diff j * planeC W i)
       - W.gamma i * W.gamma j * (W.diff i * W.diff j - W.diff j * W.diff i)) := by
  have l (r s : Axis) : W.lap r * (W.gamma s * W.diff s) =
      W.gamma s * (W.lap r * W.diff s) := by
    rw [← mul_assoc,← (W.spin_lap s r).eq,mul_assoc]
  have d (r s : Axis) : W.gamma r * W.diff r * (W.gamma s * W.diff s) =
      W.gamma r * W.gamma s * (W.diff r * W.diff s) := by
    rw [← mul_assoc,mul_assoc (W.gamma r),← (W.spin_diff s r).eq,mul_assoc,mul_assoc,mul_assoc]
  rw [W.star_inc,W.star_inc,WilsonFrame.inc,WilsonFrame.inc]
  simp only [planeC,sub_mul,mul_add,mul_sub,l,d,W.cliff j i ne.symm,
    neg_mul,one_mul,mul_one,mul_assoc]
  abel

#print axioms gamma_cos
#print axioms spin_product
#print axioms spin_hermitian
#print axioms spin_terms
end Actual1655.EvenFlux
