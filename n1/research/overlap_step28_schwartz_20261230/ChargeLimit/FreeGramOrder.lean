import ChargeLimit.FreeGramSpin

/-! Curvature covariance and the complete conjugate-transpose relation. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

lemma reflected_flip (x : Space) (i k : Fin 4) :
    Born.reflected (-theta x) i k = sign i * sign k * Born.reflected x k i := by
  rw [Born.reflected,Born.reflected,coord_flip,coord_flip,radius_flip]
  have h : Born.delta i k = sign i * sign k * Born.delta k i := by
    by_cases h : i = k
    · subst k; rw [sign_mul,one_mul]
    simp [Born.delta,h,Ne.symm h]
  rw [h]
  ring

lemma tensor_flip (x : Space) (d e : Cube.Pair) :
    Born.tensor (-theta x) e.val.1 e.val.2 d.val.1 d.val.2 =
      (clock d * clock d) * (clock e * clock e) *
      Born.tensor x d.val.1 d.val.2 e.val.1 e.val.2 := by
  rw [Born.exterior,Born.exterior,← clock_square,← clock_square]
  simp only [radius_flip,reflected_flip]
  ring

lemma tensor_star (x : Space) (i j k l : Fin 4) :
    star (Born.tensor x i j k l) = Born.tensor x i j k l := by
  have hd (u v : Fin 4) : star (Born.delta u v) = Born.delta u v := by
    by_cases h : u = v <;> simp [Born.delta,h]
  simp only [Born.tensor,Born.H,star_sub,star_mul,star_div₀,star_add,star_pow,
    coord_star,radius_star,hd,star_ofNat]
  ring

lemma clock_one (d : Cube.Pair) : star (clock d) * clock d = 1 := by
  by_cases h : d.val.1 = 3 <;> by_cases k : d.val.2 = 3 <;>
    simp [clock,label,timeFactor,h,k]

lemma clock_star (d : Cube.Pair) : star (clock d) = (clock d)⁻¹ :=
  eq_inv_of_mul_eq_one_left (clock_one d)

theorem order (x : Space) (a b : Cube.Input) :
    gram (-theta x) a b = star (gram x b a) := by
  rw [gram_eq,gram_eq,spin_flip,Matrix.conjTranspose_apply,tensor_flip,
    star_mul,star_div₀,star_neg,tensor_star,star_mul,clock_star,clock_star]
  have h₁ := clock_ne a.1
  have h₂ := clock_ne b.1
  field_simp

end ChargeLimit.FreeGram
