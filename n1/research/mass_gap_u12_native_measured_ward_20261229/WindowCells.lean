import XuGap.WindowVariation

/-!
# Arbitrary joint cells and a finite list of signed matchings

The assignment to a cell is completely general. In particular it can
duplicate a height on the two ends, permute the slots, or coarsen them.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.Measured.Window

variable {A B C H J R : Type*} [DecidableEq B] [NormedField R]

def block (s : Finset C) (label : C → B) (u : C → R) (b : B) :=
  ∑ c ∈ s, if label c = b then u c else 0

theorem block_bound (s : Finset C) (t : Finset B) (label : C → B) (u : C → R) :
    (∑ b ∈ t, ‖block s label u b‖) ≤ ∑ c ∈ s, ‖u c‖ := by
  calc
    _ ≤ ∑ b ∈ t, ∑ c ∈ s, ‖if label c = b then u c else 0‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ c ∈ s, ∑ b ∈ t, ‖if label c = b then u c else 0‖ := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      by_cases h : label c ∈ t <;> simp [apply_ite norm, h]

omit [DecidableEq B] in
theorem family_bound (p : Finset A) (t : Finset B) (z : A → B → R) {D : ℝ}
    (hz : ∀ a ∈ p, (∑ b ∈ t, ‖z a b‖) ≤ D) :
    (∑ b ∈ t, ‖∑ a ∈ p, z a b‖) ≤ p.card * D := by
  refine le_trans (Finset.sum_le_sum (fun b _ => norm_sum_le p (fun a => z a b))) ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum hz).trans_eq (by simp)

variable [Fintype J] [DecidableEq J]

/-- w may include the sign, one common vacuum, spectators and any unit
mask. Each matching may send its tuples to cells differently. -/
def cells (p : Finset A) (s : A → J → Finset H) (label : A → (J → H) → B)
    (w : A → (J → H) → R) (x : A → J → H → R) (b : B) :=
  ∑ a ∈ p, block (Fintype.piFinset (s a)) (label a) (fun c => w a c * tensor (x a) c) b

theorem cells_difference (p : Finset A) (s : A → J → Finset H)
    (label : A → (J → H) → B) (w : A → (J → H) → R) (x y : A → J → H → R) (b : B) :
    cells p s label w x b - cells p s label w y b =
      ∑ a ∈ p, block (Fintype.piFinset (s a)) (label a)
        (fun c => w a c * tensor (x a) c - w a c * tensor (y a) c) b := by
  simp only [cells, block, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp

theorem cells_variation (p : Finset A) (t : Finset B) (s : A → J → Finset H)
    (label : A → (J → H) → B) (w : A → (J → H) → R) (x y : A → J → H → R)
    {L M e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hw : ∀ a ∈ p, ∀ c ∈ Fintype.piFinset (s a), ‖w a c‖ ≤ L)
    (hx : ∀ a ∈ p, ∀ j, (∑ v ∈ s a j, ‖x a j v‖) ≤ M)
    (hy : ∀ a ∈ p, ∀ j, (∑ v ∈ s a j, ‖y a j v‖) ≤ M)
    (hd : ∀ a ∈ p, ∀ j, (∑ v ∈ s a j, ‖x a j v - y a j v‖) ≤ e) :
    (∑ b ∈ t, ‖cells p s label w x b - cells p s label w y b‖) ≤
      p.card * (L * (rate (Fintype.card J) M * e)) := by
  simp only [cells_difference]
  refine family_bound p t (fun a => block (Fintype.piFinset (s a)) (label a)
    (fun c => w a c * tensor (x a) c - w a c * tensor (y a) c)) ?_
  intro a ha
  exact (block_bound _ _ _ _).trans (common_multiplier _ _ _ _ hL (hw a ha)
    (tensor_variation _ _ _ he (hx a ha) (hy a ha) (hd a ha)))

#print axioms XuGap.Measured.Window.block
#print axioms XuGap.Measured.Window.block_bound
#print axioms XuGap.Measured.Window.family_bound
#print axioms XuGap.Measured.Window.cells
#print axioms XuGap.Measured.Window.cells_difference
#print axioms XuGap.Measured.Window.cells_variation

end XuGap.Measured.Window
