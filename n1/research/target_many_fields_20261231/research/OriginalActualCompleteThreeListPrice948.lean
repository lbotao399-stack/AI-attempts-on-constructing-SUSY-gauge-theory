import OriginalActualCompletePathMatrix948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix
namespace OriginalActualCompletePathMatrix948
variable {l m n : Type}

/-- Positive complete row bound, evaluated on individual occurrence prices. -/
def PathRow [Fintype n] (A : PathMatrix m n) (r : ℝ) : Prop :=
  ∀ i, (∑ j, absPrice A i j) ≤ r

def PathBoth [Fintype m] [Fintype n] (A : PathMatrix m n) (r : ℝ) : Prop :=
  PathRow A r ∧ PathRow (transposePath A) r

theorem pathRow_mul [Fintype m] [Fintype n]
    (A : PathMatrix l m) (B : PathMatrix m n) (a b : ℝ)
    (hb : 0 ≤ b) (hA : PathRow A a) (hB : PathRow B b) :
    PathRow (mulPath A B) (a*b) := by
  intro i
  rw [absPrice_mulPath]
  calc
    (∑ j, (absPrice A * absPrice B) i j) =
        ∑ k, absPrice A i k * (∑ j, absPrice B k j) := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ k, absPrice A i k * b := Finset.sum_le_sum
        (fun k _ => mul_le_mul_of_nonneg_left (hB k) (absPrice_nonneg A i k))
    _ = (∑ k, absPrice A i k)*b := by rw [Finset.sum_mul]
    _ ≤ a*b := mul_le_mul_of_nonneg_right (hA i) hb

theorem pathBoth_mul [Fintype l] [Fintype m] [Fintype n]
    (A : PathMatrix l m) (B : PathMatrix m n) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : PathBoth A a) (hB : PathBoth B b) :
    PathBoth (mulPath A B) (a*b) := by
  refine ⟨pathRow_mul A B a b hb hA.1 hB.1, ?_⟩
  intro j
  have hr := pathRow_mul (transposePath B) (transposePath A) b a ha hB.2 hA.2 j
  rw [absPrice_mulPath, absPrice_transposePath, absPrice_transposePath] at hr
  rw [absPrice_transposePath, absPrice_mulPath, Matrix.transpose_mul]
  simpa only [mul_comm a b] using hr

theorem pathBoth_add [Fintype m] [Fintype n] (A B : PathMatrix m n) (a b : ℝ)
    (hA : PathBoth A a) (hB : PathBoth B b) :
    PathBoth (addPath A B) (a+b) := by
  constructor
  · intro i
    rw [absPrice_addPath]
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    exact add_le_add (hA.1 i) (hB.1 i)
  · intro j
    rw [absPrice_transposePath, absPrice_addPath, Matrix.transpose_add]
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    have ha := hA.2 j
    have hb := hB.2 j
    rw [absPrice_transposePath] at ha hb
    exact add_le_add ha hb

theorem pathBoth_transpose [Fintype m] [Fintype n] (A : PathMatrix m n) (a : ℝ)
    (hA : PathBoth A a) : PathBoth (transposePath A) a := by
  refine ⟨hA.2, ?_⟩
  intro i
  rw [absPrice_transposePath, absPrice_transposePath, Matrix.transpose_transpose]
  exact hA.1 i

/-- Literal actual ordered pair. N is the actual complementary occupied
path source, kept as its own ordered physical paths, not synthesized
from a numerical matrix difference. -/
noncomputable def orderedPath [Fintype m] (Y : PathMatrix n m)
    (M N : PathMatrix m m) (X : PathMatrix m n) : PathMatrix n n :=
  addPath (transposePath (mulPath (mulPath Y M) X)) (mulPath (mulPath Y N) X)

theorem orderedPath_signed [Fintype m] [DecidableEq m] (Y : PathMatrix n m)
    (M N : PathMatrix m m) (X : PathMatrix m n)
    (hN : signed N = 1-signed M) :
    signed (orderedPath Y M N X) =
      OriginalActualRectangularThreeListContraction948.orderedContract
        (signed M) (signed X) (signed Y) := by
  simp only [orderedPath, signed_addPath, signed_transposePath, signed_mulPath,
    OriginalActualRectangularThreeListContraction948.orderedContract, hN]

theorem orderedPathBoth [Fintype m] [Fintype n] (Y : PathMatrix n m)
    (M N : PathMatrix m m) (X : PathMatrix m n) (y b x : ℝ)
    (hy : 0 ≤ y) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hY : PathBoth Y y) (hM : PathBoth M b) (hN : PathBoth N b)
    (hX : PathBoth X x) : PathBoth (orderedPath Y M N X) (2*y*b*x) := by
  have h1 := pathBoth_mul (mulPath Y M) X (y*b) x
    (mul_nonneg hy hb) hx (pathBoth_mul Y M y b hy hb hY hM) hX
  have h2 := pathBoth_mul (mulPath Y N) X (y*b) x
    (mul_nonneg hy hb) hx (pathBoth_mul Y N y b hy hb hY hN) hX
  have h := pathBoth_add (transposePath (mulPath (mulPath Y M) X))
    (mulPath (mulPath Y N) X) (y*b*x) (y*b*x)
    (pathBoth_transpose _ _ h1) h2
  have he : y*b*x+y*b*x=2*y*b*x := by ring
  rw [he] at h
  exact h

end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.pathBoth_mul
#print axioms OriginalActualCompletePathMatrix948.pathBoth_add
#print axioms OriginalActualCompletePathMatrix948.orderedPath_signed
#print axioms OriginalActualCompletePathMatrix948.orderedPathBoth
