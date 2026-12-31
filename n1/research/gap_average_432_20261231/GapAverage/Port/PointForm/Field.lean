import GapAverage.Port.SectorExpansion
import LatticeDag.SectorNodes
import GapAverage.Port.PointForm.Decay

/-! # The leaf `FieldAtPoint`

The matrix elements `f ↦ ⟨w, φ_V(f) v⟩` of one field between smooth vectors have one order for all `v` and `w`, by `field_bound`. A derivative of `f` moves to
a generator on `v` or on `w`, so their span is closed under derivatives. The spectrum condition is not used. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace LineDeriv

open Filter GoT GoT.Theory LatticeGap SchwartzKernel

namespace PointForm

variable {T : Theory}

/-- The matrix elements of one field between smooth vectors. -/
def elements (T : Theory) (V : T.L) : Submodule ℂ (Test →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ (Set.range fun p : T.U.smooth × T.U.smooth => Point.elt V p.1 p.2)

theorem elt_deriv (h : Fields T) (V : T.L) (w v : T.U.smooth) (e : E4) (f : Test) :
    Point.elt V w v (dir e f) = Point.elt V w (T.U.gen e v) f + Point.elt V (T.U.gen e w) v f := by
  have g := LinearMap.congr_fun (LatticeDag.Sectors.gen_field h e V f) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at g
  have g' : T.field V (dir e f) v = T.field V f (T.U.gen e v) - T.U.gen e (T.field V f v) := by
    rw [← neg_sub, g, neg_neg]; rfl
  rw [Point.elt_apply, Point.elt_apply, Point.elt_apply, g', Submodule.coe_sub, inner_sub_right, Energy.gen_inner T.U e (T.field V f v) w, sub_neg_eq_add]

theorem elements_tame (h : Fields T) (V : T.L) : ∃ m, Tame m (elements T V) := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, s, hC⟩ := hN 0
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) s
  refine ⟨m, fun L hL => ?_, fun L hL e => ?_⟩
  · induction hL using Submodule.span_induction with
    | mem L hL =>
      obtain ⟨⟨w, v⟩, rfl⟩ := hL
      refine ⟨‖(w : T.H)‖ * (|C| * ‖(T.U.energy N v : T.H)‖), by positivity, fun f => ?_⟩
      have b := hC f v
      rw [Point.energy_zero, zero_add] at b
      have n : 0 ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := apply_nonneg _ _
      calc ‖Point.elt V w v f‖ ≤ ‖(w : T.H)‖ * ‖(T.field V f v : T.H)‖ := norm_inner_le_norm _ _
        _ ≤ ‖(w : T.H)‖ * (|C| * sn m f * ‖(T.U.energy N v : T.H)‖) := by
          refine mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (norm_nonneg _)
          exact (mul_le_mul_of_nonneg_right (le_abs_self C) n).trans (mul_le_mul_of_nonneg_left (hm f) (abs_nonneg C))
        _ = _ := by ring
    | zero => exact ⟨0, le_rfl, fun f => by simp⟩
    | add L L' _ _ a b =>
      obtain ⟨A, A0, hA⟩ := a
      obtain ⟨B, B0, hB⟩ := b
      exact ⟨A + B, add_nonneg A0 B0, fun f => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hA f) (hB f))⟩
    | smul c L _ a =>
      obtain ⟨A, A0, hA⟩ := a
      refine ⟨‖c‖ * A, mul_nonneg (norm_nonneg _) A0, fun f => ?_⟩
      rw [LinearMap.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA f) (norm_nonneg _)
  · induction hL using Submodule.span_induction with
    | mem L hL =>
      obtain ⟨⟨w, v⟩, rfl⟩ := hL
      have e' : Point.elt V w v ∘ₗ dir e = Point.elt V w (T.U.gen e v) + Point.elt V (T.U.gen e w) v := LinearMap.ext fun f => elt_deriv h V w v e f
      change Point.elt V w v ∘ₗ dir e ∈ _
      rw [e']
      exact add_mem (Submodule.subset_span ⟨(w, T.U.gen e v), rfl⟩) (Submodule.subset_span ⟨(T.U.gen e w, v), rfl⟩)
    | zero => rw [LinearMap.zero_comp]; exact zero_mem _
    | add L L' _ _ a b => rw [LinearMap.add_comp]; exact add_mem a b
    | smul c L _ a => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ c a

/-- **The leaf.** -/
theorem fieldAtPoint : LatticeDag.Sectors.FieldAtPoint := fun T h _ V v w => by
  obtain ⟨m, hm⟩ := elements_tame h V
  obtain ⟨c, hc⟩ := hm.exists_limit (L := Point.elt V w v) (Submodule.subset_span ⟨(w, v), rfl⟩) (0 : E4)
  exact ⟨c, fun e he => hc e he⟩

end PointForm
