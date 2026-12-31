import ChargeLimit.WedgeExchange
import ChargeLimit.SpinDecomposition
import ChargeLimit.CompactVectors
import ChargeLimit.EuclideanPair

/-! Orient a pair of test supports by a spatial rotation. Nonzero
matrix entries preserve parity in each slot, so reindexing the sum
does not change the sign. -/
noncomputable section
open Paper
namespace ChargeLimit.Rotation
open Ordered Reconstruction Tubes Physical Physical.Frames
variable {k : ℕ} {i j : Fin k} {D : Data} {f : Fin k → Test} {A : Spin}

lemma acted_support (A : Spin) (f : Fin k → Test) (i : Fin k) {x : X}
    (hx : x ∈ tsupport (acted A f i)) : L A⁻¹ x ∈ tsupport (f i) := by
  apply closure_minimal (t:=(L A⁻¹) ⁻¹' tsupport (f i)) _
    ((isClosed_tsupport _).preimage (L A⁻¹).continuous) hx
  intro y hy
  exact subset_tsupport _ (show f i (L A⁻¹ y) ≠ 0 by rw [← acted_apply]; exact hy)

lemma parity {l r : Paper.Field} (h : covariance A l r ≠ 0) :
    l.fermionic ↔ r.fermionic := by
  cases l <;> cases r <;> simp_all [covariance,Paper.Field.fermionic]

lemma matrix_phase {l r : Fin k → Paper.Field} (h : matrix A l r ≠ 0) (i j : Fin k) :
    phase (r i) (r j) = phase (l i) (l j) := by
  have hp (a : Fin k) := parity ((Finset.prod_ne_zero_iff.mp h) a (Finset.mem_univ _))
  have hi := hp i
  have hj := hp j
  unfold phase
  split_ifs <;> tauto

lemma matrix_permute (A : Spin) (l r : Fin k → Paper.Field) (σ : Equiv.Perm (Fin k)) :
    matrix A (l ∘ σ) (r ∘ σ) = matrix A l r :=
  Equiv.prod_comp σ (fun a => covariance A (l a) (r a))

def Fits (A : Spin) (f g : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, |(L A (x-y)) 3| < (L A (x-y)) 2

lemma acted_wedge (h : Fits A (f i) (f j)) {x : Points k}
    (hx : x ∈ tsupport (packet (acted A f))) : InWedge i j x := by
  have he := h _ (acted_support A f i (packet_support (u:=acted A f) hx i)) _
    (acted_support A f j (packet_support (u:=acted A f) hx j))
  rw [map_sub,inverse',inverse'] at he
  exact he

theorem Angular.rotated (h : Angular D) (hd : Envelope D) (hi : Isotropic D)
    (hij : i.val+1 = j.val) (hc : ∀ a, HasCompactSupport (⇑(f a)))
    (hA : SpatialSpin A) (hw : Fits A (f i) (f j)) (l : Fin k → Paper.Field) :
    D.moment (tuple l f) = phase (l i) (l j) *
      D.moment (tuple (l ∘ Equiv.swap i j) (f ∘ Equiv.swap i j)) := by
  have he := row_iff.mp (hi.row hd.regular hA) (k:=k)
  let σ := Equiv.swap i j
  let τ := Equiv.arrowCongr σ.symm (Equiv.refl Paper.Field)
  rw [he l f,he (l ∘ σ) (f ∘ σ)]
  conv_rhs => rw [← τ.sum_comp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = phase (l i) (l j) * (matrix A (l ∘ σ) (r ∘ σ) *
    D.moment (tuple (r ∘ σ) (acted A f ∘ σ)))
  rw [matrix_permute]
  by_cases hz : matrix A l r = 0
  · simp [hz]
  have h1 (a : Fin k) : HasCompactSupport (⇑(acted A f a)) :=
    CompactVectors.push_compact 0 A (hc a)
  rw [h.wedge hd hij h1 (fun _ hx => acted_wedge hw hx) r,matrix_phase hz]
  dsimp only [σ]
  ring

end ChargeLimit.Rotation
