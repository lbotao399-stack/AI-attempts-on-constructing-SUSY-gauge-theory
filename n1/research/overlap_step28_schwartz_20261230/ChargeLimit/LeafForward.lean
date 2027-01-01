import ChargeLimit.LeafGain

/-! The uncentered insertion has the same principal coefficient, with only a first-difference remainder here. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

lemma scale_size (c : ℝ) (f : Scalar N) : size (c • f) = |c| * size f := by
  have he : mass (c • f) = c^2 * mass f := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [size,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

def point (A : Edges N) (i j : Fin 4) : Scalar N :=
  fun x => 4 * minimizing N A i j (fineSite x)

lemma trial_at (A : Edges N) (x : Sites N) (i j : Fin 4) :
    spread (curl A) i j (fineSite x) = curl A i j x / 4 := by
  rw [← at_root,spread_node,lo_root,lo_root,blend_root]

theorem point_error (A : Edges N) (i j : Fin 4) :
    size (point A i j - curl A i j) ≤ 2048 * roughness (curl A) := by
  have he : point A i j - curl A i j =
      (-4:ℝ) • slice (defect A i j) 0 := by
    funext x
    simp only [point,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,slice,defect,add_zero,trial_at]
    ring
  rw [he,scale_size,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hs := (size_slice (defect A) 0 i j).trans (close A)
  linarith only [hs]

end ChargeLimit.Whitney
