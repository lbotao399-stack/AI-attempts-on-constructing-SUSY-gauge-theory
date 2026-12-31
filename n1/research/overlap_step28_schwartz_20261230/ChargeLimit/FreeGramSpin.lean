import ChargeLimit.FreeGramAxis

/-! The spin term with the order of the endpoints reversed through the reflection plane. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

lemma adjoint_gamma (i : Fin 4) : (gamma i)ᴴ = gamma i := YM.CF.gammaAdj i

lemma coord_star (x : Space) (i : Fin 4) : star (Born.coord x i) = Born.coord x i := by
  simp [Born.coord]

lemma radius_star (x : Space) : star (Born.radius x) = Born.radius x := by
  simp [Born.radius]

lemma radius_flip (x : Space) : Born.radius (-theta x) = Born.radius x := by
  simp [Born.radius]

lemma coord_flip (x : Space) (i : Fin 4) :
    Born.coord (-theta x) i = -(sign i) * Born.coord x i := by
  change Born.coord (-reverseTime x) i = _
  by_cases h : i = 3 <;> simp [Born.coord,sign,reverseTime,h]

lemma gamma_sign (i : Fin 4) :
    (-sign i) • (gamma i * gamma 3) = gamma 3 * gamma i := by
  by_cases h : i = 3
  · subst i; simp [sign]
  rw [skew h,sign,if_neg h,neg_smul,one_smul,neg_neg]

lemma spin_flip (x : Space) :
    Born.spinLine (-theta x) * gamma 3 = (Born.spinLine x * gamma 3)ᴴ := by
  rw [Matrix.conjTranspose_mul,adjoint_gamma]
  simp only [Born.spinLine,Born.rad,radius_flip,Born.slash,Matrix.smul_mul,
    Matrix.sum_mul,coord_flip,mul_comm (-sign _),mul_smul,gamma_sign,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,adjoint_gamma,star_inv₀,star_pow,
    radius_star,coord_star,Matrix.mul_smul,Matrix.mul_sum]

end ChargeLimit.FreeGram
