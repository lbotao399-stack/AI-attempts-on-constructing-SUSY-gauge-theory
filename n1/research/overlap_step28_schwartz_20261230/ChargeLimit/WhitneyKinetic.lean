import ChargeLimit.WhitneyOff

/-! The minimizing curvature differs from the subdivision trial by
one derivative. The effective quadratic action differs by two derivatives. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def defect (A : Edges N) := spread (curl A) - minimizing N A

lemma defect_mem (A : Edges N) : defect A ∈ vertical N := by
  rw [defect,← curl_up]
  exact difference (down_up A)

lemma defect_sq (A : Edges N) : action (defect A) = pairFaces (spread (curl A)) (defect A) := by
  rw [← self]
  conv_lhs => lhs; unfold defect
  rw [sub_left,normal _ (defect_mem A),sub_zero]

theorem close (A : Edges N) : total (defect A) ≤ 512 * roughness (curl A) := by
  rcases (total_nonneg (defect A)).eq_or_lt with he|hp
  · rw [← he]
    exact mul_nonneg (by norm_num) (roughness_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [← sq,total_sq,defect_sq,mul_assoc]
  exact (le_abs_self _).trans (off A (defect_mem A))

theorem squared (A : Edges N) : action (defect A) ≤ 512^2 * slope (curl A) := by
  have he := pow_le_pow_left₀ (total_nonneg _) (close A) 2
  rwa [total_sq,mul_pow,roughness_sq] at he

theorem loss_eq (A : Edges N) : energy (up A) = schur A + action (defect A) := by
  rw [pythagoras (down_up A),curl_up,defect]

theorem kinetic (A : Edges N) :
    0 ≤ energy A - schur A ∧ energy A - schur A ≤ 262160 * slope (curl A) := by
  refine ⟨sub_nonneg.mpr (bounds A).2,?_⟩
  linarith only [trial A,loss_eq A,squared A]

theorem flat (A : Edges N) : schur A = 0 ↔ curl A = 0 := by
  obtain ⟨ha,hb⟩ := bounds A
  constructor
  · intro h
    apply definite
    exact le_antisymm (show energy A ≤ 0 by linarith) (positive _)
  intro h
  have hz : energy A = 0 := by simp [energy,h,action,mass]
  linarith only [ha,hb,hz]

end ChargeLimit.Whitney
