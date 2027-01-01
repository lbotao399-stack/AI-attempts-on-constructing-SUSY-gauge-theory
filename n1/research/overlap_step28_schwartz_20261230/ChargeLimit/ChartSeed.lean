import ChargeLimit.ChartFree

/-! Represent a coarse logarithm by the corresponding fixed crossing coordinates and zero elsewhere. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

open TreeHaar (reserved branch)
variable {X Y : Field N} {A : Tree.Links N}

def seed (N : ℕ+) : Tree.Links N →ₗ[ℝ] Field N where
  toFun A i := if h : i.1 ∈ range (Haar.straight N) then A i.2 h.choose.2 h.choose.1 else 0
  map_add' A B := by ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' t A := by ext i; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

lemma component (A : Tree.Links N) (i : Index N) :
    seed N A i = if h : i.1 ∈ range (Haar.straight N) then A i.2 h.choose.2 h.choose.1 else 0 :=
  rfl

lemma seed_le (A : Tree.Links N) : ‖seed N A‖ ≤ ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [component]
  split
  · next h =>
    exact (norm_le_pi_norm _ h.choose.1).trans
      ((norm_le_pi_norm _ h.choose.2).trans (norm_le_pi_norm _ i.2))
  rw [norm_zero]
  exact norm_nonneg _

lemma crossing (A : Tree.Links N) (e : Edge N) (a : Fin 3) :
    seed N A (Haar.straight N e,a) = A a e.2 e.1 := by
  have he : Haar.straight N e ∈ range (Haar.straight N) := mem_range_self e
  rw [component,dif_pos he,(Haar.straight N).injective he.choose_spec]

lemma root (A : Tree.Links N) (p : TreeHaar.Child N) (a : Fin 3) :
    seed N A (branch N p,a) = 0 := by
  have he : branch N p ∉ range (Haar.straight N) := by
    rintro ⟨e,h⟩
    exact TreeHaar.separate e ⟨p,h.symm⟩
  rw [component,dif_neg he]

def Fiber (A : Tree.Links N) (X : Field N) := Free (X - seed N A)

lemma Fiber.sub (hx : Fiber A X) (hy : Fiber A Y) : Free (X-Y) := by
  simpa only [sub_sub_sub_cancel_right] using (Free.sub hx hy)

lemma Fiber.add (A : Tree.Links N) (h : Free X) : Fiber A (seed N A + X) := by
  rwa [Fiber,add_sub_cancel_left]

lemma Fiber.fixed (h : Fiber A X) : Forest.Fixed (field X) := by
  apply TreeHaar.fixed_iff.mpr
  intro p
  have e : (fun a => X (branch N p,a)) = 0 := by
    funext a
    exact (sub_eq_zero.mp (h (branch N p,a) ⟨Sum.inl p,rfl⟩)).trans (root A p a)
  change link (fun a => X (branch N p,a)) = 1
  rw [e,link_zero]

lemma Fiber.product (h : Fiber A X) : fermionLinks (field X) = Tree.lift A 1 := by
  funext e
  rw [← TreeHaar.last_eq h.fixed]
  have he : (fun a => X (Haar.straight N e,a)) = fun a => A a e.2 e.1 :=
    funext fun a => (sub_eq_zero.mp (h (Haar.straight N e,a) ⟨Sum.inr e,rfl⟩)).trans (crossing A e a)
  change link (fun a => X (Haar.straight N e,a)) = _
  rw [he]
  rfl

end ChargeLimit.Chart
