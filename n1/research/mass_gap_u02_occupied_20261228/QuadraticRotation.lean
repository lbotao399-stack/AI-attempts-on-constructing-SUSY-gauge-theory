import XuGap.PairRotation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Rotation of finite quadratic products, retaining the constant term

The single-line polynomial has degree two. Expanding in words with
possibly repeated labels avoids any convergence or division hypothesis.
-/

variable {R J : Type} [Ring R] [Algebra ℂ R]

def secondOrder (A : R) : R := 1 + A + (2⁻¹:ℂ) • (A * A)

theorem quadratic_expansion (F : R →ₗ[ℂ] ℂ) (A B T : R) :
    F (A * (secondOrder B * T)) =
      F (A*T) + F (A*B*T) + 2⁻¹ * F (A*B*B*T) := by
  simp only [secondOrder,add_mul,one_mul,mul_add,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,map_add,map_smul,smul_eq_mul,mul_assoc]

theorem expand_prefix (F : R →ₗ[ℂ] ℂ) (P Q : J → R)
    (h : ∀ l : List J, F (l.map P).prod = F (l.map Q).prod)
    (s l : List J) :
    F ((l.map P).prod * (s.map (secondOrder ∘ P)).prod) =
      F ((l.map Q).prod * (s.map (secondOrder ∘ Q)).prod) := by
  induction s generalizing l with
  | nil => simpa only [List.map_nil,List.prod_nil,mul_one] using h l
  | cons x s ih =>
    simp only [List.map_cons,List.prod_cons,Function.comp_apply,quadratic_expansion]
    have u := ih (l ++ [x])
    have v := ih (l ++ [x,x])
    simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc] at u v
    rw [ih l,u,v]

theorem quadratic_rotation (F : R →ₗ[ℂ] ℂ) (P Q : J → R)
    (h : ∀ l : List J, F (l.map P).prod = Complex.I^l.length * F (l.map Q).prod)
    (s : List J) :
    F (s.map (secondOrder ∘ P)).prod =
      F (s.map (fun x => secondOrder (Complex.I • Q x))).prod := by
  have t (l : List J) :
      F (l.map P).prod = F (l.map (fun x => Complex.I • Q x)).prod := by
    have prod : (l.map (fun x => Complex.I • Q x)).prod =
        Complex.I^l.length • (l.map Q).prod := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,
          Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,List.length_cons,pow_succ']
    rw [prod,map_smul,smul_eq_mul,h]
  simpa only [List.map_nil,List.prod_nil,one_mul] using
    expand_prefix F P (fun x => Complex.I • Q x) t s []

#print axioms XuGap.OriginalMeasure.Occupied.quadratic_expansion
#print axioms XuGap.OriginalMeasure.Occupied.expand_prefix
#print axioms XuGap.OriginalMeasure.Occupied.quadratic_rotation

end XuGap.OriginalMeasure.Occupied
