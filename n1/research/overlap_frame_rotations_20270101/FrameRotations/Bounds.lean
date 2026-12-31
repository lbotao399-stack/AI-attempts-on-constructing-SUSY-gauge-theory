import FrameRotations.Near

/-! The upper and lower size estimates keep their exact powers. The two adjacent constants for the shell can be different. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
namespace FrameRotations

variable {M : Free} {T : Theory} {F H : Frame M T}

theorem sandwich {a b C D X Y p t : ℝ} (hp : 0 ≤ p)
    (hd : 0 ≤ D) (hx : X ≤ D * a) (h : a ≤ C * p * b) (hb : b ≤ Y * t)
    (bt : 0 ≤ b) : X ≤ D * |C| * Y * p * t := by
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) hp) bt)
  refine (hx.trans (mul_le_mul_of_nonneg_left
    (h'.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) hp))) hd)).trans ?_
  exact le_of_eq (by ring)

theorem Near.sizes (h : Near F H) (hr : H.r = F.r) (z : F.Sizes) : H.Sizes := by
  refine ⟨hr.symm ▸ z.r_pos,hr.symm ▸ z.top,?_,?_⟩
  · intro N v
    obtain ⟨C,a⟩ := z.up N v
    obtain ⟨D,d,u⟩ := h.bounded N
    refine ⟨D*C,fun i => ?_⟩
    rw [hr,mul_assoc]
    exact (u i v).trans (mul_le_mul_of_nonneg_left (a i) d)
  · intro N f e
    obtain ⟨C,a⟩ := z.down N f e
    obtain ⟨Y,_,b⟩ := h.symm.bounded (N+1)
    refine ⟨1 * |C| * Y,fun i v => ?_⟩
    let x := (H.J (N+1) i).symm v
    have p := a i (F.J (N+1) i x)
    rw [LinearEquiv.symm_apply_apply] at p
    have u := b i x
    unfold x at u
    rw [LinearEquiv.apply_symm_apply] at u
    rw [hr]
    exact sandwich (Real.rpow_nonneg (zero_le_one.trans (z.r_pos i)) _)
      zero_le_one (by rw [one_mul]) p u (norm_nonneg _)

end FrameRotations

#print axioms FrameRotations.sandwich
#print axioms FrameRotations.Near.sizes
