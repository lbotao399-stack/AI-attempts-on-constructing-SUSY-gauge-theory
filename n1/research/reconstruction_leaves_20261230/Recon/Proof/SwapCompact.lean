import Recon.Stmt.Swap
import OddSplit

/-! # The node `SwapCompact`

Near two points at spacelike distance the supports are in one wedge. `OddLocal.glue` joins the neighbourhoods, first in `g`, then in `h`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

namespace Recon

/-- Two points at spacelike distance have neighbourhoods in one wedge. -/
theorem exists_wedge {x y : E4} (h : (x 0 - y 0) ^ 2 < spaceSq (x - y)) : ∃ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 ∧
    ∃ U V : Set E4, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ a ∈ U, ∀ b ∈ V, |b 0 - a 0| < ∑ s : Fin 3, e s * (b s.succ - a s.succ) := by
  let q : ℝ := ∑ s : Fin 3, (y s.succ - x s.succ) ^ 2
  have hq : (y 0 - x 0) ^ 2 < q := by
    have a : spaceSq (x - y) = q := Finset.sum_congr rfl fun s _ => by rw [PiLp.sub_apply]; ring
    rw [← a]; linarith [show (y 0 - x 0) ^ 2 = (x 0 - y 0) ^ 2 by ring]
  have q0 : 0 < q := (sq_nonneg _).trans_lt hq
  have r0 : √q ≠ 0 := (Real.sqrt_pos.mpr q0).ne'
  let e : Fin 3 → ℝ := fun s => (y s.succ - x s.succ) / √q
  have e1 : ∑ s, e s ^ 2 = 1 := by
    simp only [e, div_pow, Real.sq_sqrt q0.le, ← Finset.sum_div]
    exact div_self q0.ne'
  have e2 : ∑ s : Fin 3, e s * (y s.succ - x s.succ) = √q := by
    rw [← mul_left_inj' r0, Real.mul_self_sqrt q0.le, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by simp only [e]; field_simp; ring
  have o : IsOpen {p : E4 × E4 | |p.2 0 - p.1 0| < ∑ s : Fin 3, e s * (p.2 s.succ - p.1 s.succ)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨U, V, oU, oV, xU, yV, w⟩ := isOpen_prod_iff.mp o x y (by
    show |y 0 - x 0| < ∑ s : Fin 3, e s * (y s.succ - x s.succ)
    rw [e2]; exact Real.lt_sqrt_of_sq_lt (by rwa [sq_abs]))
  exact ⟨e, e1, U, V, oU, oV, xU, yV, fun a ha b hb => w (Set.mk_mem_prod ha hb)⟩

/-- **The node `SwapCompact`.** -/
theorem swapCompact : SwapCompact := by
  intro T P Q s H h g ch cg sp v
  let E : Test → Test → Prop := fun f k => T.field P f (T.field Q k v) = s • T.field Q k (T.field P f v)
  have near (x) (hx : x ∈ tsupport h) : ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧ ∀ f : Test, HasCompactSupport f → tsupport f ⊆ U → E f g := by
    let F : Test → Prop := fun k => ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧ ∀ f : Test, HasCompactSupport f → tsupport f ⊆ U → E f k
    have add (k k' : Test) (h1 : F k) (h2 : F k') : F (k + k') := by
      obtain ⟨U, oU, xU, a⟩ := h1
      obtain ⟨U', oU', xU', a'⟩ := h2
      refine ⟨U ∩ U', oU.inter oU', ⟨xU, xU'⟩, fun f cf hf => ?_⟩
      have b := a f cf (hf.trans Set.inter_subset_left)
      have b' := a' f cf (hf.trans Set.inter_subset_right)
      simp only [E, map_add, LinearMap.add_apply, smul_add] at b b' ⊢
      rw [b, b']
    obtain ⟨V, _, hV, z⟩ := OddLocal.glue F ⟨Set.univ, isOpen_univ, trivial, fun f _ _ => by simp [E]⟩ add cg fun y hy => by
      obtain ⟨e, he, U, V, oU, oV, xU, yV, w⟩ := exists_wedge (sp x hx y hy)
      exact ⟨V, oV, yV, fun k ck hk => ⟨U, oU, xU, fun f cf hf => H e he f k cf ck (fun a ha b hb => w a (hf ha) b (hk hb)) v⟩⟩
    exact z g cg hV
  obtain ⟨U, _, hU, z⟩ := OddLocal.glue (fun f => E f g) (by simp [E]) (fun f f' a a' => by
    simp only [E, map_add, LinearMap.add_apply, smul_add] at a a' ⊢
    rw [a, a']) ch near
  exact z h ch hU

example : SwapCompact := swapCompact

end Recon
