import ChargeLimit.CloverGauge
import ChargeLimit.CloverSmooth
import Paper.Theory

/-! Actual gauge-invariant Grassmann insertion. The gauge action on
observables is the one used by the block map of the article. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite

def letter (x : Lattice N) (i j r : Fin 4) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ a, strength U x i j a • gluino (x,r,a)

lemma rotated (t : Lattice N → SU2) (x : Lattice N) (r : Fin 4) (a : Fin 3) :
    subst (rotate t) (gluino (x,r,a)) =
      ∑ b, adjoint (t x) a b • gluino (x,r,b) := by
  change subst (rotate t) (gen _) = _
  rw [subst_gen]
  simp [Fintype.sum_prod_type,rotate,one_apply,ite_smul,ite_mul,gen,gluino]

lemma columns (g : SU2) (b c : Fin 3) :
    ∑ a, adjoint g a b * adjoint g a c = if b = c then 1 else 0 := by
  simp_rw [← adjoint_inverse g _ b]
  rw [← Matrix.mul_apply,← adjoint_mul,inv_mul_cancel,adjoint_one,one_apply]

theorem letter_invariant (t : Paper.Lattice (N*2) → SU2) (x : Lattice N) (i j r : Fin 4) :
    turned t (letter x i j r) = letter x i j r := by
  funext U
  simp only [turned,letter,strength,curvature_gauge,map_sum,map_smul,
    rotated,Function.comp_apply,Finset.smul_sum,smul_smul,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [← Finset.sum_smul,Finset.sum_comm]
  have aux (D E F : ℂ) : D * E * F = D * F * E := mul_right_comm _ _ _
  simp_rw [aux (adjoint (t (fineSite x)) _ _)
    (curvature U (fineSite x) i j _) _,← Finset.sum_mul,columns]
  simp [ite_mul]

theorem letter_smooth (x : Lattice N) (i j r : Fin 4) :
    Smooth (letter x i j r) :=
  Smooth.sum _ fun a => (curvature_smooth (fineSite x) i j a).smul (smooth_const _)

end ChargeLimit.Clover
