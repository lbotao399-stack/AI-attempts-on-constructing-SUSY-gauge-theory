import ChargeLimit.CubeUnpack

/-! The input rotation is exterior square on curvature times the spin
lift. This file computes multiplication by its 24 by 24 matrix. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def entry (p : Pair) (r s : Fin 4) :=
  liftPair (fun q => if q = p then 1 else 0) r s

lemma sum_entry (F : Pair → ℂ) (r s : Fin 4) :
    ∑ p, F p * entry p r s = liftPair F r s := by
  rcases lt_trichotomy r s with h|rfl|h
  · simp [entry,liftPair,h]
  · simp [entry,liftPair]
  simp [entry,liftPair,h,h.not_gt]

def twoSign (i r s : Fin 4) := sign i r * sign i s

def exterior (i j : Fin 4) (p q : Pair) :=
  twoSign i q.val.1 q.val.2 *
    entry p (Equiv.swap i j q.val.1) (Equiv.swap i j q.val.2)

def X (i j : Fin 4) : Matrix Input Input ℂ :=
  Matrix.of fun p q => exterior i j p.1 q.1 * turn i j p.2 q.2

lemma X_mul (i j : Fin 4) (C : Coeff) (v : Output) (q : Pair) (b : Fin 4) :
    (C * X i j) v (q,b) =
      twoSign i q.val.1 q.val.2 * ∑ t, liftPair (fun p => C v (p,t))
        (Equiv.swap i j q.val.1) (Equiv.swap i j q.val.2) * turn i j t b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← sum_entry,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by simp only [X,of_apply,exterior]; ring

lemma Rows.mul_X (h : Rows c A) (i j μ : Fin 4) (a : Fin 2) (q : Pair) (b : Fin 4) :
    (pack c A * X i j) (μ,a) (q,b) =
      twoSign i q.val.1 q.val.2 * (A μ (Equiv.swap i j q.val.1)
        (Equiv.swap i j q.val.2) * turn i j) (idx c a) b := by
  rw [X_mul,Matrix.mul_apply]
  simp_rw [← unpack_idx c,h.unpack_pack]

end ChargeLimit.Cube
