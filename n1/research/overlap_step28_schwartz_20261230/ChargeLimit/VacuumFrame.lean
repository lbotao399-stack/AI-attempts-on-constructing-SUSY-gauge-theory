import ChargeLimit.JointVacua

/-! All joint eigenvectors have nonzero weight in the cyclic vacuum.
The subspaces they generate are mutually orthogonal. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory}

structure Frame (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)] where
  e : OrthonormalBasis (Size W) ℂ (Fixed W)
  diag : ∀ i, Eigen W (e i)

variable (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)]

theorem frame : Nonempty (Frame W) := by
  obtain ⟨e,h⟩ := diagonalize W
  exact ⟨e,h⟩

namespace Frame
variable {W} (F : Frame W) {A B : Op T}

def c (i : Size W) : ℂ := ⟪F.e i,omega W⟫_ℂ

def weight (i : Size W) : ℝ := ‖F.c i‖^2

lemma expand : ∑ i, F.c i • F.e i = omega W := by
  simpa only [OrthonormalBasis.repr_apply_apply,c] using F.e.sum_repr (omega W)

lemma sum_weights : ∑ i, F.weight i = ‖T.vacuum‖^2 := by
  have h := F.e.sum_inner_mul_inner (omega W) (omega W)
  have he (i : Size W) : ⟪omega W,F.e i⟫_ℂ * ⟪F.e i,omega W⟫_ℂ = (F.weight i:ℂ) := by
    rw [← inner_conj_symm (omega W) (F.e i),mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp only [weight,c,Complex.ofReal_pow]
  simp only [he,← Complex.ofReal_sum,inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

lemma nonzero (i : Size W) : F.c i ≠ 0 := by
  intro hc
  let M := (innerSL ℂ (F.e i)).ker
  have hm : M = ⊤ := by
    apply fixed_span W M.closed_of_finiteDimensional
    intro w hw
    obtain ⟨D,hd,he⟩ := (local_product T hw).1.adjoint (kinBase W)
    obtain ⟨z,hz⟩ := F.diag i _ hd
    have hk : projectedWord W w = compress W (product T w) (omega W) := by
      change project W (product T w (vacuum (kinBase W))) =
        project W (action W (product T w) (omega W))
      rw [action_omega W (local_product T hw).1]
    change ⟪F.e i,projectedWord W w⟫_ℂ = 0
    rw [hk,← compress_adj W (local_product T hw).1 hd he,hz,inner_smul_left,
      show ⟪F.e i,omega W⟫_ℂ = 0 from hc,mul_zero]
  have hi : ⟪F.e i,F.e i⟫_ℂ = 0 := (show F.e i ∈ M by rw [hm]; trivial)
  exact F.e.orthonormal.ne_zero i (inner_self_eq_zero.mp hi)

lemma pos (i : Size W) : 0 < F.weight i := pow_pos (norm_pos_iff.mpr (F.nonzero i)) _

lemma orthogonal {i j : Size W} (h : i ≠ j) (ha : LocalPoly A) (hb : LocalPoly B) :
    ⟪action W A (F.e i),action W B (F.e j)⟫_ℂ = 0 := by
  obtain ⟨D,hd,he⟩ := ha.adjoint (kinBase W)
  obtain ⟨z,hz⟩ := F.diag j _ (hd.mul hb)
  rw [action_product W hd ha he.symm hb,← compress_right,hz,inner_smul_right,
    F.e.orthonormal.inner_eq_zero h,mul_zero]

end Frame
end ChargeLimit.Vacua
