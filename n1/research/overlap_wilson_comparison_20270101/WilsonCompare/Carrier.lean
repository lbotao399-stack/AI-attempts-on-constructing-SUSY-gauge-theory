import WilsonCompare.Isometry

/-! The original Gram remainder and the index survive change of carrier. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I I ℂ} {K : Matrix J J ℂ} {U : Matrix J I ℂ}
variable [Nonempty I]

theorem Iso.norm (p : Iso U) : ‖U‖ = 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [p.src,norm_one] at e
  nlinarith [norm_nonneg U]

theorem Iso.bound (p : Iso U) (A : Matrix I I ℂ) :
    ‖carry U A‖ ≤ ‖A‖ := by
  refine (Matrix.l2_opNorm_mul (U*A) Uᴴ).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,p.norm,mul_one]
  exact (Matrix.l2_opNorm_mul U A).trans (by rw [p.norm,one_mul])

theorem Iso.gram (p : Iso U) {r : ℝ} (a : Gram H r) : Gram (carry U H) r := by
  obtain ⟨P,E,x,u,y,e⟩ := a.witness
  refine ⟨carry_herm _ a.herm,carry U P,carry U E,x.mul_mul_conjTranspose_same _,
    (p.bound P).trans u,(p.bound E).trans y,?_⟩
  rw [p.square,e,carry_add,carry_add,p.one]

theorem Iso.error (p : Iso U) (K : Matrix J J ℂ) (H : Matrix I I ℂ) :
    ‖K - carry U H‖ ≤ ‖K * U - U * H‖ := by
  have e := Matrix.l2_opNorm_mul (K * U - U * H) Uᴴ
  rwa [Matrix.l2_opNorm_conjTranspose,p.norm,mul_one,Matrix.sub_mul,Matrix.mul_assoc,
    p.dst,Matrix.mul_one] at e

variable [Nonempty J]

theorem Iso.index (p : Iso U) (a : Covered H) (b : Covered K) (e : K * U = U * H) :
    signIndex K = signIndex H := by
  have m : matrixSign K = (U * matrixSign H) * Uᴴ := by
    rw [← natural a b e, Matrix.mul_assoc,p.dst, Matrix.mul_one]
  rw [signIndex,signIndex,m,Matrix.trace_mul_cycle,p.src,Matrix.one_mul]

theorem compare (p : Iso U) (a : Gram H (5/8)) (b : Gram K (5/8))
    (e : ‖K * U - U * H‖ ≤ 1/2) : signIndex K = signIndex H := by
  have g := p.gram a
  exact (near b g ((p.error K H).trans e)).trans
    (p.index (a.cover (by norm_num)) (g.cover (by norm_num)) (p.intertwines H))

end WilsonCompare

#print axioms WilsonCompare.Iso.norm
#print axioms WilsonCompare.Iso.bound
#print axioms WilsonCompare.Iso.gram
#print axioms WilsonCompare.Iso.error
#print axioms WilsonCompare.Iso.index
#print axioms WilsonCompare.compare
