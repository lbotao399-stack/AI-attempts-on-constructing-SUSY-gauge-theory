import Recon.Proof.SortTools

/-! Finite spectral support, with no choice of basis on a subspace. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A product of linear factors with roots in s kills v. -/
inductive Roots (R : Module.End ℂ V) (s : Set ℂ) : V → Prop where
  | zero : Roots R s 0
  | step {v : V} {a : ℂ} (ha : a ∈ s) (h : Roots R s (R v - a • v)) : Roots R s v

variable {R : Module.End ℂ V} {s t : Set ℂ} {v w : V}

theorem factor (h : Roots R s v) (b : ℂ) : Roots R s (R v - b • v) := by
  induction h with
  | zero => simp only [map_zero, smul_zero, sub_zero]; exact .zero
  | @step v a ha hv ih =>
    apply Roots.step ha
    rw [map_sub, map_smul] at ih ⊢
    convert ih using 1
    module

theorem addition (h : Roots R s v) (g : Roots R s w) : Roots R s (v + w) := by
  induction h generalizing w with
  | zero => simpa only [zero_add] using g
  | @step v a ha hv ih =>
    apply Roots.step ha
    rw [map_add, smul_add, add_sub_add_comm]
    exact ih (factor g a)

theorem scale (h : Roots R s v) (c : ℂ) : Roots R s (c • v) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | @step v a ha hv ih =>
    apply Roots.step ha
    rw [map_smul, smul_comm a c, ← smul_sub]
    exact ih

theorem roots_span {A : Set V} (h : ∀ x ∈ A, ∃ a ∈ s, R x = a • x) (hx : v ∈ Submodule.span ℂ A) :
    Roots R s v := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, e⟩ := h x hx
    exact Roots.step ha (by rw [e, sub_self]; exact .zero)
  | zero => exact .zero
  | add _ _ _ _ a b => exact addition a b
  | smul c _ _ a => exact scale a c

theorem eigen_exclude (h : Roots R s v) {a : ℂ} (ha : a ∉ s) (e : R v = a • v) : v = 0 := by
  induction h with
  | zero => rfl
  | @step v b hb hv ih =>
    have ne : a - b ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hb))
    have z := ih (by rw [map_sub, map_smul, e, map_smul, e]; module)
    rw [e, ← sub_smul] at z
    exact (smul_eq_zero.mp z).resolve_left ne

theorem separate (h : Roots R s v) (g : Roots R t v) (dis : ∀ a ∈ s, a ∉ t) : v = 0 := by
  induction h with
  | zero => rfl
  | @step v a ha hv ih =>
    exact eigen_exclude g (dis a ha) (sub_eq_zero.mp (ih (factor g a)))

end ChargeSquare

#print axioms ChargeSquare.factor
#print axioms ChargeSquare.addition
#print axioms ChargeSquare.scale
#print axioms ChargeSquare.roots_span
#print axioms ChargeSquare.eigen_exclude
#print axioms ChargeSquare.separate
