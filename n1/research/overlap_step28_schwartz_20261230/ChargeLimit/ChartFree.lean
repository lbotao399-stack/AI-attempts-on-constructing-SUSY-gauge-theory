import ChargeLimit.ChartCount

/-! Orthogonal projection onto the free components of the anchored two-link fiber. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

open TreeHaar (branch reserved)
variable {X Y : Field N}

def Free (X : Field N) := ∀ i : Index N, i.1 ∈ range (reserved N) → X i = 0

def mask (N : ℕ+) : Field N →ₗ[ℝ] Field N where
  toFun X i := if i.1 ∈ range (reserved N) then 0 else X i
  map_add' X Y := by ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' t X := by ext i; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

lemma mask_apply (X : Field N) (i : Index N) :
    mask N X i = if i.1 ∈ range (reserved N) then 0 else X i := rfl

lemma masked (X : Field N) : Free (mask N X) := fun _ hi => if_pos hi
lemma Free.eq (h : Free X) : mask N X = X := by
  funext i
  rw [mask_apply]
  split
  · exact (h i ‹_›).symm
  rfl

lemma Free.sub (h : Free X) (k : Free Y) : Free (X-Y) :=
  fun i hi => by rw [Pi.sub_apply,h i hi,k i hi,sub_zero]

lemma Free.branch (h : Free X) {e : Edge (N*2)} (he : e ∈ range (TreeHaar.branch N))
    (a : Fin 3) : X (e,a) = 0 := by
  obtain ⟨p,rfl⟩ := he
  exact h _ ⟨Sum.inl p,rfl⟩

lemma Free.slice (h : Free X) : Forest.Slice (links X) :=
  fun a x _ _ hb => h.branch (TreeHaar.tree_mem x hb) a

lemma Free.down (h : Free X) : Tree.block (links X) = 0 := by
  funext a i x
  rw [Tree.block,Whitney.down_formula]
  exact (congrArg₂ (· + ·) (h.branch (TreeHaar.first x i) a)
    (h (Haar.straight N (x,i),a) ⟨Sum.inr (x,i),rfl⟩)).trans (add_zero _)

lemma Free.gap (h : Free X) : sq X ≤ 32 * Tree.kinetic (links X) := by
  rw [← mass]
  exact Forest.uniform_gap h.slice h.down

lemma inner_mask (X Y : Field N) : inner (mask N X) Y = inner X (mask N Y) := by
  exact Finset.sum_congr rfl fun i _ => by rw [mask_apply,mask_apply]; split <;> simp

end ChargeLimit.Chart
