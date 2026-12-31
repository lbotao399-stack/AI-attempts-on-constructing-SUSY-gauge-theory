import ChargeLimit.FreeGramDiag

/-! Homogeneity under real dilation of a separation vector. These are pointwise identities, before integrating the tests. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

variable {r : ℝ}

lemma coord_scale (r : ℝ) (x : Space) (i : Fin 4) :
    Born.coord (r • x) i = (r:ℂ) * Born.coord x i := by
  simp [Born.coord]

lemma radius_scale (r : ℝ) (x : Space) :
    Born.radius (r • x) = (r:ℂ)^2 * Born.radius x := by
  rw [Born.radius,Born.radius,norm_smul,Real.norm_eq_abs,Complex.ofReal_mul,mul_pow,
    ← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow]

lemma reflected_scale (hr : 0 < r) (x : Space) (i k : Fin 4) :
    Born.reflected (r • x) i k = Born.reflected x i k := by
  rw [Born.reflected,Born.reflected,coord_scale,coord_scale,radius_scale]
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

lemma tensor_scale (hr : 0 < r) (x : Space) (i j k l : Fin 4) :
    Born.tensor (r • x) i j k l = ((r:ℂ)^4)⁻¹ * Born.tensor x i j k l := by
  rw [Born.exterior,Born.exterior,radius_scale,mul_pow,← pow_mul]
  simp only [reflected_scale hr,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

lemma spin_scale (hr : 0 < r) (x : Space) :
    Born.spinLine (r • x) = ((r:ℂ)^3)⁻¹ • Born.spinLine x := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : Born.slash (r • x) = (r:ℂ) • Born.slash x := by
    simp only [Born.slash,coord_scale,Finset.smul_sum,mul_smul]
  rw [Born.spinLine,Born.spinLine,hs,Born.rad,Born.rad,radius_scale,
    smul_smul,smul_smul,mul_pow,_root_.mul_inv_rev]
  congr 1
  field_simp

theorem point_scale (hr : 0 < r) (x : Space) (a b : Cube.Input) :
    gram (r • x) a b = ((r:ℂ)^7)⁻¹ * gram x a b := by
  rw [gram_eq,gram_eq,tensor_scale hr,spin_scale hr,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,show 7 = 4 + 3 from rfl,pow_add,_root_.mul_inv_rev]
  ring

end ChargeLimit.FreeGram
