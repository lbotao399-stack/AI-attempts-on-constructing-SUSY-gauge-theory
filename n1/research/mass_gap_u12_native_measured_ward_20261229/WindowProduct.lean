import XuGap.WindowVariation
import XuGap.WindowDraw

/-!
# Absolute marked heights with one intact complementary coefficient

The old sublist may contain equation terms, births and fine contacts.
It is used as a single scalar, with both a crude and a sharp budget.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

variable {J H I R : Type*} [Fintype J] [DecidableEq J] [NormedField R]

def mass (t : J → Finset H) (a : J → H → R) (u : R) : ℝ :=
  ∑ c ∈ Fintype.piFinset t, ‖tensor a c * u‖

/-- Upon replacement only the difference uses the crude budget. -/
theorem split_mass (t : J → Finset H) (a b : J → H → R) (u : R) {K W P Q : ℝ}
    (hk : ‖u‖ ≤ K) (hw : ‖u‖ ≤ W)
    (hp : (∑ c ∈ Fintype.piFinset t, ‖tensor a c - tensor b c‖) ≤ P)
    (hq : (∑ c ∈ Fintype.piFinset t, ‖tensor b c‖) ≤ Q) :
    mass t a u ≤ P * K + Q * W := by
  have kn := (norm_nonneg _).trans hk
  have wn := (norm_nonneg _).trans hw
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hp kn)
    (mul_le_mul_of_nonneg_right hq wn))
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [norm_mul]
  have h : ‖tensor a c‖ ≤ ‖tensor a c-tensor b c‖ + ‖tensor b c‖ := by
    simpa only [sub_add_cancel] using norm_add_le (tensor a c - tensor b c) (tensor b c)
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

theorem product_bound (t : J → Finset H) (a b : J → H → R) (u : R)
    {K W M e δ : ℝ} (he : 0 ≤ e) (hle : δ ≤ M)
    (ha : ∀ j, (∑ v ∈ t j, ‖a j v‖) ≤ M)
    (hb : ∀ j, (∑ v ∈ t j, ‖b j v‖) ≤ δ)
    (hd : ∀ j, (∑ v ∈ t j, ‖a j v - b j v‖) ≤ e)
    (hk : ‖u‖ ≤ K) (hw : ‖u‖ ≤ W) :
    mass t a u ≤ rate (Fintype.card J) M * e * K + δ ^ Fintype.card J * W :=
  split_mass t a b u hk hw (tensor_variation t a b he ha
    (fun j => (hb j).trans hle) hd) (tensor_le t b hb)

def heights (S : Display I H R) (p : J → I × I) (u : R) :=
  mass (fun _ => S.grid)
    (fun j c => S.w (p j).1 (p j).2 c * S.actual (p j).1 (p j).2 c) u

/-- One term of a prescribed matching. The same grid is used at
distinct positions. The heights at distinct pairs are independent
summation indices. -/
theorem marked (S : Display I H R) (p : J → I × I) (u : R)
    {K W M e δ : ℝ} (he : 0 ≤ e) (hle : δ ≤ M)
    (h : S.Bounds M e δ) (hk : ‖u‖ ≤ K) (hw : ‖u‖ ≤ W) :
    heights S p u ≤ rate (Fintype.card J) M * e * K + δ ^ Fintype.card J * W := by
  unfold heights
  refine product_bound _ _ (fun j c => S.w (p j).1 (p j).2 c * S.refLine (p j).1 (p j).2 c)
    _ he hle ?_ ?_ ?_ hk hw
  · intro j
    simp only [norm_mul]
    exact h.actual _ _
  · intro j
    simp only [norm_mul]
    exact h.refLine _ _
  · intro j
    simp only [← mul_sub, norm_mul]
    exact h.variation _ _

#print axioms XuGap.Measured.Window.mass
#print axioms XuGap.Measured.Window.split_mass
#print axioms XuGap.Measured.Window.product_bound
#print axioms XuGap.Measured.Window.heights
#print axioms XuGap.Measured.Window.marked

end XuGap.Measured.Window
