import ChargeLimit.GreenProject
import ChargeLimit.ChartSeed

/-! Exact equality between the coordinate affine fiber and the previously verified linear tree slice. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

open TreeHaar (branch)
variable {X : Field N} {A : Tree.Links N}

lemma Fiber.tree (h : Fiber A X) (p : TreeHaar.Child N) (a : Fin 3) :
    X (branch N p,a) = 0 :=
  (sub_eq_zero.mp (h (branch N p,a) ⟨Sum.inl p,rfl⟩)).trans (root A p a)

lemma Fiber.cross (h : Fiber A X) (e : Edge N) (a : Fin 3) :
    X (Haar.straight N e,a) = A a e.2 e.1 :=
  (sub_eq_zero.mp (h (Haar.straight N e,a) ⟨Sum.inr e,rfl⟩)).trans (crossing A e a)

lemma Fiber.slice (h : Fiber A X) : Forest.Slice (links X) := by
  intro a x b i hb
  obtain ⟨p,hp⟩ := TreeHaar.tree_mem x hb
  change X ((Whitney.node x b,i),a) = 0
  rw [← hp,h.tree]

lemma branch_zero (h : Forest.Slice (links X)) (p : TreeHaar.Child N) (a : Fin 3) :
    X (branch N p,a) = 0 := by
  obtain ⟨x,b,i,hb,hp⟩ := TreeHaar.child p
  rw [hp]
  exact h a x b i hb

lemma down_eq (h : Forest.Slice (links X)) (a : Fin 3) (i : Fin 4) (x : Lattice N) :
    Tree.block (links X) a i x = X (Haar.straight N (x,i),a) := by
  rw [Tree.block,Whitney.down_formula]
  have h0 : links X a i (fineSite x) = 0 := by
    obtain ⟨p,hp⟩ := TreeHaar.first x i
    change X ((fineSite x,i),a) = 0
    rw [← hp]
    exact branch_zero h _ _
  rw [h0,zero_add]
  rfl

lemma Fiber.down (h : Fiber A X) : Tree.block (links X) = A :=
  funext fun a => funext fun i => funext fun x =>
    (down_eq h.slice a i x).trans (h.cross (x,i) a)

theorem fiber_iff :
    Fiber A X ↔ Forest.Slice (links X) ∧ Tree.block (links X) = A := by
  refine ⟨fun h => ⟨h.slice,h.down⟩,?_⟩
  rintro ⟨h,hp⟩ ⟨e,a⟩ ⟨p|e',he⟩
  · change branch N p = e at he
    subst e
    rw [Pi.sub_apply,branch_zero h,root,sub_self]
  change Haar.straight N e' = e at he
  subst e
  rw [Pi.sub_apply,crossing,← down_eq h,hp,sub_self]

theorem optimum_mem (A : Tree.Links N) : Fiber A (encode (Forest.optimum N A)) :=
  fiber_iff.mpr ⟨Forest.optimum_slice A,Forest.optimum_project A⟩

end ChargeLimit.Chart
