import ChargeLimit.WhitneyEnergy

/-! The real dot product on the ordered face table. Strict positivity
will be used only after passing from links to curvatures. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def dot (f g : Scalar N) := ∑ x, f x * g x
def pairFaces (F G : Faces N) := ∑ i, ∑ j, dot (F i j) (G i j)

lemma symmetry (F G : Faces N) : pairFaces F G = pairFaces G F := by
  simp only [pairFaces,dot,mul_comm]

lemma add_left (F G H : Faces N) : pairFaces (F+G) H = pairFaces F H + pairFaces G H := by
  simp only [pairFaces,dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma sub_left (F G H : Faces N) : pairFaces (F-G) H = pairFaces F H - pairFaces G H := by
  simp only [pairFaces,dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma scale_left (r : ℝ) (F G : Faces N) : pairFaces (r • F) G = r * pairFaces F G := by
  simp only [pairFaces,dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma add_right (F G H : Faces N) : pairFaces F (G+H) = pairFaces F G + pairFaces F H := by
  rw [symmetry,add_left,symmetry G,symmetry H]
lemma sub_right (F G H : Faces N) : pairFaces F (G-H) = pairFaces F G - pairFaces F H := by
  rw [symmetry,sub_left,symmetry G,symmetry H]
lemma scale_right (r : ℝ) (F G : Faces N) : pairFaces F (r • G) = r * pairFaces F G := by
  rw [symmetry,scale_left,symmetry]

lemma self (F : Faces N) : pairFaces F F = action F := by
  simp only [pairFaces,dot,action,mass,sq]

lemma definite (h : action F = 0) : F = 0 := by
  funext i j x
  have hs : (F i j x)^2 ≤ mass (F i j) := Finset.single_le_sum
    (f:=fun y => (F i j y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  exact sq_eq_zero_iff.mp (le_antisymm ((hs.trans (component F i j)).trans_eq h) (sq_nonneg _))

theorem subtract (F G : Faces N) :
    action (F-G) = action F + action G - 2 * pairFaces F G := by
  rw [← self,sub_left,sub_right,sub_right,self,self,symmetry G F]
  ring

end ChargeLimit.Whitney
