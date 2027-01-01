import ChargeLimit.WhitneyPair

/-! Cauchy estimates in unnormalized lattice units. Both the link
spacing and the number of sites stay out of these constants. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def size (f : Scalar N) := Real.sqrt (mass f)
def rough (f : Scalar N) := Real.sqrt (vary f)
def total (F : Faces N) := Real.sqrt (action F)
def roughness (F : Faces N) := Real.sqrt (slope F)

lemma size_nonneg (f : Scalar N) : 0 ≤ size f := Real.sqrt_nonneg _
lemma rough_nonneg (f : Scalar N) : 0 ≤ rough f := Real.sqrt_nonneg _
lemma total_nonneg (F : Faces N) : 0 ≤ total F := Real.sqrt_nonneg _
lemma roughness_nonneg (F : Faces N) : 0 ≤ roughness F := Real.sqrt_nonneg _
lemma size_sq (f : Scalar N) : (size f)^2 = mass f := Real.sq_sqrt (pos f)
lemma total_sq (F : Faces N) : (total F)^2 = action F := Real.sq_sqrt (positive F)
lemma rough_sq (f : Scalar N) : (rough f)^2 = vary f := Real.sq_sqrt (varies f)
lemma roughness_sq (F : Faces N) : (roughness F)^2 = slope F := Real.sq_sqrt (variation F)

lemma component_vary (F : Faces N) (i j : Fin 4) : vary (F i j) ≤ slope F :=
  (Finset.single_le_sum (f:=fun j => vary (F i j)) (fun _ _ => varies _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j, vary (F i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => varies _) (Finset.mem_univ i))

lemma cauchy (f g : Scalar N) : |dot f g| ≤ size f * size g := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg _) (size_nonneg _))
  rw [sq_abs,mul_pow,size_sq,size_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ f g

lemma size_add (f g : Scalar N) : size (f+g) ≤ size f + size g := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg _) (size_nonneg _))
  have he : mass (f+g) = mass f + 2*dot f g + mass g := by
    simp only [mass,dot,Pi.add_apply,add_sq,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  rw [add_sq,size_sq,size_sq,size_sq,he]
  linarith only [(abs_le.mp (cauchy f g)).2]

end ChargeLimit.Whitney
