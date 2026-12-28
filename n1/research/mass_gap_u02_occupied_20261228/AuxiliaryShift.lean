import XuGap.ChargeGaussian
import XuGap.JointInjection

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Adding an independent Gaussian shifts the centered contact

The last slot can be passed to the original bra. Its error is an
annihilator on the reference bra after every preceding joint word.
-/

variable {I : Type} [Fintype I]

def visit (M : Matrix I I ℂ) (l : List (Test I)) (a : Bra I) : Bra I :=
  l.foldl (fun b f => centered M f b) a

theorem visit_cons (M : Matrix I I ℂ) (l : List (Test I)) (a : Bra I) (f : Test I) :
    visit M (f::l) a = visit M l (centered M f a) := rfl

theorem visit_last (M : Matrix I I ℂ) (l : List (Test I)) (a : Bra I) (f : Test I) :
    visit M (l ++ [f]) a = centered M f (visit M l a) := by
  rw [visit,List.foldl_append]
  rfl

def jointRead (M : Matrix I I ℂ) (l : List (Test I)) (W V : Ket I) :=
  read ((l.map (joint M)).prod (product W V))

variable (M : Matrix I I ℂ) {K : Matrix I I ℂ} {V : Ket I}

theorem centered_sum (f : Test I) (a : Bra I) :
    centered (M+K) f a = centered M f a + remove (f ᵥ* K) a := by
  rw [centered_apply,centered_apply,Matrix.vecMul_add,map_add,LinearMap.add_apply,add_assoc]

theorem gaussian_step (h : Auxiliary K V) (f : Test I) (W : Ket I) :
    joint M f (product W V) = product (W.comp (centered (M+K) f)) V +
      excess (f ᵥ* K) (product W V) := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp only [joint_eval,excess_eval,LinearMap.add_apply,product_apply,LinearMap.comp_apply,
    centered_sum,map_add,h.descend,add_mul]
  abel

theorem auxiliary_shift (h : Auxiliary K V) (l : List (Test I)) (W : Ket I) :
    jointRead M l W V = W (visit (M+K) l 1) := by
  induction l using List.reverseRecOn generalizing W with
  | nil =>
    change W 1 * V 1 = W 1
    rw [h.vacuum,mul_one]
  | append_singleton l f ih =>
    rw [jointRead,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
      Module.End.mul_apply,gaussian_step M h,map_add,map_add,forget_excess,add_zero,visit_last]
    exact ih _

#print axioms XuGap.OriginalMeasure.Occupied.visit_cons
#print axioms XuGap.OriginalMeasure.Occupied.visit_last
#print axioms XuGap.OriginalMeasure.Occupied.centered_sum
#print axioms XuGap.OriginalMeasure.Occupied.gaussian_step
#print axioms XuGap.OriginalMeasure.Occupied.auxiliary_shift

end XuGap.OriginalMeasure.Occupied
