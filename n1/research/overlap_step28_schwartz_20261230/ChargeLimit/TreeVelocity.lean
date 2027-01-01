import ChargeLimit.TreeCoordinates

/-! Entrywise first velocities at the flat connection. First derivatives of products and inverses are taken in SU(2). -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

structure Starts (f : ℝ → SU2) (X : Mat) : Prop where
  initial : f 0 = 1
  entries : ∀ i j, HasDerivAt (fun t => (f t).val i j) (X i j) 0

variable {X Y : Mat}

lemma Starts.matrix (h : Starts f X) : HasDerivAt (fun t => (f t).val) X 0 :=
  matrix_deriv h.entries

lemma Starts.product (h : Starts f X) (k : Starts g Y) :
    Starts (fun t => f t * g t) (X+Y) := by
  refine ⟨by simp [h.initial,k.initial],fun i j => ?_⟩
  have he : HasDerivAt (fun t => ∑ l, (f t).val i l * (g t).val l j)
      (∑ l, (X i l * (g 0).val l j + (f 0).val i l * Y l j)) 0 :=
    HasDerivAt.fun_sum (fun l _ => (h.entries i l).mul (k.entries l j))
  rw [h.initial,k.initial,Finset.sum_add_distrib] at he
  change HasDerivAt _ ((X * 1) i j + (1 * Y) i j) _ at he
  rw [mul_one,one_mul] at he
  exact he

lemma Starts.inverse (h : Starts f X) :
    Starts (fun t => (f t)⁻¹) (star X) :=
  ⟨by simp [h.initial],fun i j => (h.entries j i).star⟩

abbrev Path (f : ℝ → SU2) (v : Vec) := Starts f (gen v)

theorem combine (h : Path f v) (k : Path g w) :
    Path (fun t => f t * g t) (v+w) := by
  unfold Path
  rw [add]
  exact h.product k

theorem reverse (h : Path f v) : Path (fun t => (f t)⁻¹) (-v) := by
  unfold Path
  rw [neg,← skew]
  exact h.inverse

theorem unique (h : Path f v) (k : Path f w) : v = w :=
  injective (h.matrix.unique k.matrix)

end ChargeLimit.Tree
