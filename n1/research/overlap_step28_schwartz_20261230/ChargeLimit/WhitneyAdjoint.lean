import ChargeLimit.WhitneySlice

/-! The periodic positive scalar Laplacian. Its squared norm counts
all ordered second differences, with the zero frequencies still present. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def back (i : Fin 4) (f : Scalar N) := translate f (-unitStep i) - f
def lap (f : Scalar N) : Scalar N := ∑ i, back i (diff i f)

lemma duality (f g : Scalar N) (i : Fin 4) : dot f (back i g) = dot (diff i f) g := by
  have he := parts f (translate g (-unitStep i)) i
  have hd : diff i (translate g (-unitStep i)) = - back i g := by
    funext x
    simp [back,diff,translate]
  have ht : translate (translate g (-unitStep i)) (unitStep i) = g := by
    funext x
    simp [translate]
  rw [hd,ht] at he
  simpa only [dot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_inj] using he

lemma dot_flip (f g : Scalar N) : dot f g = dot g f := by simp only [dot,mul_comm]

lemma lap_pair (f g : Scalar N) : dot f (lap g) = ∑ i, dot (diff i f) (diff i g) := by
  simp_rw [← duality]
  simp only [lap,dot,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma lap_self (f g : Scalar N) : dot (lap f) g = dot f (lap g) := by
  rw [dot_flip,lap_pair,lap_pair]
  exact Finset.sum_congr rfl fun _ _ => dot_flip _ _

lemma lap_diff (f : Scalar N) (j : Fin 4) : diff j (lap f) = lap (diff j f) := by
  have he (i : Fin 4) : diff j (back i (diff i f)) = back i (diff i (diff j f)) := by
    rw [commute f i j]
    funext x
    simp only [back,translate,diff,Pi.sub_apply,add_right_comm x (unitStep j) (-unitStep i)]
    ring
  unfold lap
  simp_rw [← he]
  funext x
  simp only [diff,Finset.sum_apply,Finset.sum_sub_distrib]

theorem second_mass (f : Scalar N) : mass (lap f) = ∑ i, vary (diff i f) := by
  rw [← dot_self,lap_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lap_diff,dot_flip,lap_pair]
  simp only [dot_self,vary]

end ChargeLimit.Whitney
