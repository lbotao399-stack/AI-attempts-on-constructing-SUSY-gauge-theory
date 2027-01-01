import ChargeLimit.TreeVelocity

/-! Special unitarity imposes the real Lie constraints on every differentiable velocity at the identity. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

variable {X : Mat}

lemma Starts.unitary (h : Starts f X) : star X = -X := by
  have hc : (fun t => f t * (f t)⁻¹) = fun _ => 1 := by ext; simp
  have he := h.product h.inverse
  rw [hc] at he
  have hz := he.matrix.unique (hasDerivAt_const (0:ℝ) (1:Mat))
  exact eq_neg_of_add_eq_zero_right hz

lemma Starts.traceless (h : Starts f X) : trace X = 0 := by
  have hd (t : ℝ) : (f t).val.det = 1 := (mem_specialUnitaryGroup_iff.mp (f t).property).2
  have he := ((h.entries 0 0).mul (h.entries 1 1)).sub ((h.entries 0 1).mul (h.entries 1 0))
  have hconst : (fun t : ℝ =>
      (f t).val 0 0 * (f t).val 1 1 - (f t).val 0 1 * (f t).val 1 0) = fun _ => 1 :=
    funext fun t => by simpa only [det_fin_two] using hd t
  simp only [Pi.mul_def,Pi.sub_def,hconst] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) (1:ℂ))
  simpa [trace_fin_two,h.initial] using hz

def SmoothAt (f : ℝ → SU2) :=
  f 0 = 1 ∧ ∀ i j, DifferentiableAt ℝ (fun t => (f t).val i j) 0

lemma exists_matrix (h : SmoothAt f) : ∃ X : Mat, Starts f X :=
  ⟨of (fun i j => _root_.deriv (fun t => (f t).val i j) 0),h.1,
    fun i j => (h.2 i j).hasDerivAt⟩

end ChargeLimit.Tree
