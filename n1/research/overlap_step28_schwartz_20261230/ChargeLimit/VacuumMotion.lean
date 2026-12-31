import ChargeLimit.AdjointMotion
import ChargeLimit.VacuumRank

/-! For a positive word kernel, invariance of one scalar row is
equivalent to invariance of every Gram entry. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Physical.CoreDomain Physical.Frames
variable {m : Word → ℂ} {a : X} {A : Spin}

lemma motion_reverse (a : X) (A : Spin) (l : Paper.Field) (f : Test) (v : Formal) :
    motion a A (reverseField l f v) =
    ∑ i, star (covariance A l i) • reverseField i (push a A f) (motion a A v) := by
  simp only [reverseField,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    motion_prepend,mirror_push,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul,← Finset.sum_smul,conjugation_covariance]

def RowInvariant (m : Word → ℂ) (a : X) (A : Spin) :=
  ∀ w : Word, readSum m (basisMotion a A w) = m w

lemma RowInvariant.sum (h : RowInvariant m a A) (v : Formal) :
    readSum m (motion a A v) = readSum m v := by
  induction v using atom_induction with
  | hz => simp
  | ha u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | hs z w => rw [map_smul,map_smul,map_smul,motion_ket,h,read_ket]

lemma Space.row_pairing (R : Space (entry m)) (h : RowInvariant m a A)
    (u : Word) (v : Formal) :
    ⟪R.embed (basisMotion a A u),R.embed (motion a A v)⟫_ℂ =
      ⟪R.embed (ket u),R.embed v⟫_ℂ := by
  induction u generalizing v with
  | nil => rw [basisMotion,R.pairing,R.pairing,← read_gram,← read_gram,h.sum]
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    rw [basisMotion,← prepend_ket,R.adjoint_form,← ih,motion_reverse]
    simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
      inner_smul_right,starRingEnd_apply,R.adjoint_form]

theorem Positive.invariant_iff (h : Positive (entry m)) :
    Invariant (entry m) ↔ ∀ a A, RowInvariant m a A := by
  constructor
  · intro hi a A w
    rw [read_gram]
    exact hi a A [] w
  intro hi a A u v
  obtain ⟨R⟩ := h.space
  simpa only [motion_ket,R.pairing,gram_ket] using R.row_pairing (hi a A) u (ket v)

end ChargeLimit.GNS
