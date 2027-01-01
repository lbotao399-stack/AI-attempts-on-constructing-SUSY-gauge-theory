import ChargeLimit.WhitneyWalk

/-! Each translated sample of a coarse face differs in mean square by
at most 16 times the sum of the four squared first differences. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def translate (f : Scalar N) (z : Sites N) : Scalar N := fun x => f (x+z)

lemma size_shift (f : Scalar N) (z : Sites N) : size (translate f z) = size f :=
  congrArg Real.sqrt (translated f z)

lemma diff_shift (f : Scalar N) (z : Sites N) (k : Fin 4) :
    translate f (z+unitStep k) - translate f z = translate (diff k f) z := by
  funext x
  simp only [translate,Pi.sub_apply,diff,add_assoc]

lemma small_step (v f : Scalar N) (z : Sites N) (k : Fin 4) :
    |dot v (translate f (z+unitStep k)) - dot v (translate f z)| ≤ size v * rough f := by
  rw [← dot_sub,diff_shift]
  refine (cauchy _ _).trans ?_
  rw [size_shift]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (direction_le _ _)) (size_nonneg _)

theorem corner (f : Scalar N) (b : Bit) :
    size (translate f (offset b) - f) ≤ 4 * rough f := by
  let v := translate f (offset (N:=N) b) - f
  apply cancel_size (by have := rough_nonneg f; positivity)
  have he := walk (fun z => dot v (translate f z))
    (mul_nonneg (size_nonneg v) (rough_nonneg f)) (small_step v f) 0 b
  have hz : translate f 0 = f := by funext x; simp [translate]
  rw [zero_add,hz,← dot_sub] at he
  change |dot v v| ≤ _ at he
  rw [dot_self,abs_of_nonneg (pos _),← size_sq] at he
  exact he.trans_eq (by change 4 * (size v * rough f) = _ * size v; ring)

theorem cost (f : Scalar N) (b : Bit) :
    mass (translate f (offset b) - f) ≤ 16 * vary f := by
  have h := pow_le_pow_left₀ (size_nonneg _) (corner f b) 2
  rwa [size_sq,mul_pow,rough_sq,show (4:ℝ)^2 = 16 by norm_num] at h

end ChargeLimit.Whitney
