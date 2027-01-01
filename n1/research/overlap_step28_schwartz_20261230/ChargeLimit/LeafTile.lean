import ChargeLimit.LeafTrial

/-! The centered four-loop sample is an adjacent translated flux. The exact error on a vertical curl consists of two differenced strips. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def origin (i j : Fin 4) : Sites N := -unitStep j - unitStep i

theorem shifted (Z : Faces (N*2)) (i j : Fin 4) :
    (4:ℝ) • Tree.sample Z i j = flux Z (origin i j) i j := by
  funext x
  have he : fineSite x + origin i j = fineSite x - unitStep i - unitStep j := by
    unfold origin; abel
  have hj : fineSite x - unitStep i - unitStep j + unitStep i = fineSite x - unitStep j :=
    by abel
  simp only [Tree.sample,Tree.start,Tree.back,flux,tile,he,hj,sub_add_cancel,sub_zero,
    Pi.smul_apply,smul_eq_mul,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
  ring

lemma strip_zero (z : Sites (N*2)) (i k : Fin 4) :
    diff k (strip (0 : Scalar (N*2)) z i) = 0 := by
  funext x; simp [diff,strip,slice]

theorem two_strips (h : Z ∈ vertical N) (i j : Fin 4) :
    (4:ℝ) • Tree.sample Z i j =
      diff j (strip (Z j i) (-unitStep j) i) -
        diff i (strip (Z i j) (origin i j) j) := by
  obtain ⟨a,ha,rfl⟩ := vertical_iff.mp h
  have hz : flux (curl a) 0 i j = 0 := by
    rw [flux_eq,show downAt a 0 = 0 from ha]
    simp [curl,diff,funext_iff]
  have hi := bridge a (origin i j) i j i
  have hj := bridge a (-unitStep j) i j j
  rw [show origin i j + unitStep i = -unitStep j by rw [origin,sub_add_cancel],diag,
    strip_zero,sub_zero] at hi
  rw [neg_add_cancel,hz,diag,strip_zero] at hj
  rw [shifted,← hi,← neg_inj.mp (by simpa using hj :
    -flux (curl a) (-unitStep j) i j = -diff j (strip (curl a j i) (-unitStep j) i))]
  abel

lemma sample_sub (Z W : Faces (N*2)) (i j : Fin 4) :
    Tree.sample (Z-W) i j = Tree.sample Z i j - Tree.sample W i j := by
  funext x
  simp only [Tree.sample,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]

end ChargeLimit.Whitney
