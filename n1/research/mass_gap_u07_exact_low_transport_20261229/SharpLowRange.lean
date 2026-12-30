import XuGap.SharpLowSupport
import XuGap.SharpLowRawIterate

/-!
# Propagation cost of fixed polynomials and fixed iteration

One initial transpose and one round trip per subsequent step
suffice. No range condition on an inverse normal matrix occurs.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {I J X : Type} [Fintype I] [Fintype J] [PseudoMetricSpace X]
    {s : I → X} {t : J → X} {r d : ℝ}
    {A : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ J}
    {F : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I}

theorem Propagates.residual (ha : Propagates s t r A) (hr : 0 ≤ r) :
    Propagates s s (r+r) (missing A) :=
  ((propagation_id s).mono (add_nonneg hr hr)).sub (ha.adj.comp ha)

theorem Propagates.iteration (ha : Propagates s t r A) (hf : Propagates s s d F)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (j : ℕ) :
    Propagates t s (r+j*(2*r+d)) (iterate A F (j+1)) := by
  induction j with
  | zero =>
    have he : iterate A F 1 = adjoint A := by
      ext x
      simp only [iterate_succ,iterate_zero,map_zero,add_zero]
    rw [he,Nat.cast_zero,zero_mul,add_zero]
    exact ha.adj
  | succ j ih =>
    have h := (ha.residual hr).comp (hf.comp ih)
    have hu := mul_nonneg (Nat.cast_nonneg (j+1) (α := ℝ))
      (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr) hd)
    exact (ha.adj.mono (le_add_of_nonneg_right hu)).add
      (h.mono (by rw [Nat.cast_succ]; exact le_of_eq (by ring)))

/-- Coefficients are listed from constant term upwards. -/
def horner (F : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) :
    List ℂ → EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I
  | [] => 0
  | a::l => a • LinearMap.id + F.comp (horner F l)

theorem Propagates.horner_pass (hf : Propagates s s d F) (hd : 0 ≤ d)
    (l : List ℂ) : Propagates s s (l.length*d) (horner F l) := by
  induction l with
  | nil => exact propagation_zero _ _ _
  | cons a l ih =>
    rw [horner,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (((propagation_id s).scale a).mono (add_nonneg hd
      (mul_nonneg (Nat.cast_nonneg _) hd))).add (hf.comp ih)

#print axioms XuGap.SharpLow.Propagates.residual
#print axioms XuGap.SharpLow.Propagates.iteration
#print axioms XuGap.SharpLow.horner
#print axioms XuGap.SharpLow.Propagates.horner_pass

end XuGap.SharpLow
