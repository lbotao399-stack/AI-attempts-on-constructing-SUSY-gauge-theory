import Paper.Step24
import ChargeLimit.GaussianWords

/-! A right test of arbitrary degree. It carries the sign from crossing
one auxiliary mode, including when there are coincident sites. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

abbrev C (N : ℕ+) := onSpin (N:=N) chargeConj

lemma silent (r : Component N) (B : Grassmann N) :
    Paper.deriv (Sum.inl r) (physical N B) = 0 := by
  simpa only [one_mul] using ((apart_one r.1).physical B) r rfl

lemma shifted_deriv (r : Component N) (A : Grassmann N) :
    Paper.deriv (Sum.inl r) (shiftedField N A) = shiftedField N (Paper.deriv r A) := by
  induction A using grass_induction with
  | one => simp only [map_one,Paper.deriv_one,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul z x hx => rw [map_smul,map_smul,hx,map_smul,map_smul]
  | mul x p hx =>
    have h : shiftedField N (gen p) = gen (Sum.inl p) + gen (Sum.inr p) := shifted_gen p
    rw [map_mul,h,mul_add,map_add,deriv_gen,deriv_gen,hx,deriv_gen,map_sub,
      map_mul,h,mul_add]
    by_cases he : r = p <;> simp [he] <;> abel

lemma exterior_test {J : Double N →ₗ[ℂ] ℂ} (h : Parts J) (p : Component N)
    (A B : Grassmann N) :
    J (shiftedField N (A * gluino p) * physical N B) =
      J (shiftedField N A * physical N (gluino p * B)) +
        ∑ r, C N p r * J (shiftedField N (Paper.deriv r A) * physical N B) := by
  rw [map_mul (shiftedField N),shifted_gen,add_comm,mul_add,add_mul,map_add,map_mul (physical N),
    physical_gen,← mul_assoc,mul_assoc _ (aux p),move_aux,← mul_assoc,h]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
  rw [Paper.deriv_mul,silent,mul_zero,zero_add,shifted_deriv]
  change _ * J (_ * involution _ _) = _
  rw [involution_physical,flip_twice]

end ChargeLimit.Contact
