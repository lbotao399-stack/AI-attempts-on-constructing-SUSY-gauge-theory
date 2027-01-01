import ChargeLimit.LeafTranslation
import ChargeLimit.WhitneyAdjoint

/-! A coarse difference of a shifted fine strip gains a second derivative of the coarse curvature. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def lapFaces (F : Faces N) : Faces N := fun i j => lap (F i j)

lemma varied (f : Scalar N) (k : Fin 4) : vary (diff k f) ≤ mass (lap f) := by
  rw [second_mass]
  exact Finset.single_le_sum (f:=fun i => vary (diff i f))
    (fun _ _ => varies _) (Finset.mem_univ _)

theorem step_total (A : Edges N) (k : Fin 4) :
    total (defect (stepEdges A k)) ≤ 512 * total (lapFaces (curl A)) := by
  apply (close _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  rw [curl_step]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => varied _ _

lemma slice_delta (f : Scalar (N*2)) (z : Sites (N*2)) (k : Fin 4) :
    diff k (slice f z) = slice (translate f (twin k) - f) z := by
  funext x
  simp only [diff,slice,translate,Pi.sub_apply,twin,site_twice]
  congr 2
  abel

lemma strip_delta (A : Edges N) (z : Sites (N*2)) (k i j l : Fin 4) :
    diff k (strip (defect A i j) z l) = strip (defect (stepEdges A k) i j) z l := by
  have he (f g : Scalar N) : diff k (f+g) = diff k f + diff k g := by
    funext x; simp only [diff,Pi.add_apply]; ring
  rw [strip,he,slice_delta,slice_delta,strip,defect_step]

theorem one_strip (A : Edges N) (z : Sites (N*2)) (k i j l : Fin 4) :
    size (diff k (strip (defect A i j) z l)) ≤ 1024 * total (lapFaces (curl A)) := by
  rw [strip_delta]
  refine (size_strip _ _ _ _ _).trans ?_
  linarith only [step_total A k]

end ChargeLimit.Whitney
