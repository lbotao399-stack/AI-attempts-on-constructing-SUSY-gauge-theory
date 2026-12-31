import ChargeLimit.VacuumMotion
import ChargeLimit.BoostTuples

/-! Tensor expression for the transformed moment row, with the
inverse spacetime action on test functions. -/
noncomputable section
open Paper
namespace ChargeLimit.Rotation
open Physical Physical.CoreDomain Physical.Frames GNS Tubes
variable {k : ℕ} {m : Word → ℂ} {A B : Spin}

def matrix (A : Spin) (l r : Fin k → Paper.Field) := ∏ i, covariance A (l i) (r i)
def acted (A : Spin) (f : Fin k → Test) : Fin k → Test := fun i => push 0 A (f i)

lemma acted_apply (A : Spin) (f : Fin k → Test) (i : Fin k) (x : X) :
    acted A f i x = f i (L A⁻¹ x) := by
  have h := push_eval 0 A (f i) (L A⁻¹ x)
  change push 0 A (f i) (0 + L A (L A⁻¹ x)) = _ at h
  rw [zero_add,inverse'] at h
  exact h

lemma basis_tuple (A : Spin) (l : Fin k → Paper.Field) (f : Fin k → Test) :
    basisMotion 0 A (tuple l f) = ∑ r, matrix A l r • ket (tuple r (acted A f)) := by
  induction k with
  | zero => simp [tuple,matrix,basisMotion]
  | succ k ih =>
    rw [Wedge.tuple_head,← (Fin.consEquiv (fun _ : Fin (k+1) => Paper.Field)).sum_comp,
      Fintype.sum_prod_type,basisMotion,ih]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul,smul_smul,matrix,matrix,Fin.prod_univ_succ,Wedge.tuple_head,prepend_ket]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rfl

lemma row_tuple (m : Word → ℂ) (A : Spin) (l : Fin k → Paper.Field) (f : Fin k → Test) :
    readSum m (basisMotion 0 A (tuple l f)) =
      ∑ r, matrix A l r * m (tuple r (acted A f)) := by
  simp only [basis_tuple,map_sum,map_smul,read_ket,smul_eq_mul]

theorem row_iff :
    RowInvariant m 0 A ↔ ∀ {k} (l : Fin k → Paper.Field) (f : Fin k → Test),
      m (tuple l f) = ∑ r, matrix A l r * m (tuple r (acted A f)) := by
  constructor
  · intro h k l f
    rw [← row_tuple,h]
  intro h w
  have he := h (fun i => (w.get i).1) (fun i => (w.get i).2)
  rw [← row_tuple] at he
  simpa only [tuple,Prod.mk.eta,List.ofFn_get] using he.symm

lemma row_mul (ha : RowInvariant m 0 A) (hb : RowInvariant m 0 B) : RowInvariant m 0 (A*B) := by
  intro w
  have he := motion_mul 0 0 A B (ket w)
  rw [show event 0 A 0 = 0 by simp [event],motion_ket,motion_ket] at he
  rw [he,ha.sum,hb]

lemma boost_matrix (t : ℝ) (l r : Fin k → Paper.Field) :
    matrix (Wedge.boost t) l r = Wedge.weight t l r := by
  simp only [matrix,Wedge.weight,Wedge.label_real]

end ChargeLimit.Rotation
