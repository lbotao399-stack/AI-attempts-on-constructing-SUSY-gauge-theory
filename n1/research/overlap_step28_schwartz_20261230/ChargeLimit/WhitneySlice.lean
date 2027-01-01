import ChargeLimit.WhitneyTranslate
import ChargeLimit.WhitneyDown

/-! Sample any offset of the odd sublattice with no volume loss.
Summation by parts transfers differences to the coarse test. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def slice (f : Scalar (N*2)) (z : Sites (N*2)) : Scalar N := fun x => f (fineSite x + z)

def strip (f : Scalar (N*2)) (z : Sites (N*2)) (i : Fin 4) : Scalar N :=
  slice f z + slice f (z+unitStep i)

lemma slice_le (f : Scalar (N*2)) (z : Sites (N*2)) :
    mass (slice f z) ≤ mass f := by
  have he := cell_le (translate f z) root
  simp only [at_root,show mass (translate f z) = mass f from translated f z] at he
  exact he

lemma size_slice (Z : Faces (N*2)) (z : Sites (N*2)) (i j : Fin 4) :
    size (slice (Z i j) z) ≤ total Z :=
  Real.sqrt_le_sqrt ((slice_le _ _).trans (component Z i j))

lemma size_strip (Z : Faces (N*2)) (z : Sites (N*2)) (i j k : Fin 4) :
    size (strip (Z i j) z k) ≤ 2 * total Z :=
  (size_add _ _).trans ((add_le_add (size_slice _ _ _ _) (size_slice _ _ _ _)).trans_eq
    (two_mul _).symm)

theorem parts (f g : Scalar N) (k : Fin 4) :
    dot f (diff k g) = - dot (diff k f) (translate g (unitStep k)) := by
  have he := shift (fun x => f x * g x) (unitStep k)
  simp only [dot,diff,translate,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [he,neg_sub]

theorem strip_bound (f : Scalar N) (Z : Faces (N*2)) (z : Sites (N*2)) (i j k l : Fin 4) :
    |dot f (diff l (strip (Z i j) z k))| ≤ 2 * (rough f * total Z) := by
  rw [parts,abs_neg]
  refine (cauchy _ _).trans ?_
  rw [size_shift,mul_left_comm]
  exact mul_le_mul (Real.sqrt_le_sqrt (direction_le _ _)) (size_strip _ _ _ _ _)
    (size_nonneg _) (rough_nonneg _)

end ChargeLimit.Whitney
