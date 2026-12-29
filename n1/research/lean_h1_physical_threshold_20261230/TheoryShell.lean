import TheoryBand

/-!
# Every right neighborhood of the floor contains a nonzero spectral shell

The lower endpoint of the shell can itself be chosen strictly greater
than the floor. Both endpoints use the original translation spectrum.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem shell (h : SYM T) (M : Model T) {d : ℝ} (hd : edge M < d) :
    ∃ a : ℝ, edge M < a ∧ a < d ∧ ∃ v : T.U.smooth, ‖(v : T.H)‖ = 1 ∧
      M.J.cut a v = 0 ∧ M.J.cut d v = v := by
  classical
  have diff : ∃ a : ℝ, edge M < a ∧ a < d ∧ M.J.cut a ≠ M.J.cut d := by
    by_contra! no
    apply nonflat_above h M hd
    rw [← (probe h M).2.1]
    ext x
    have below : M.J.cut (edge M) (M.J.cut d x) = M.J.cut d x := by
      apply M.J.cut_right
      intro r hr
      by_cases rd : r < d
      · rw [no r hr rd]; exact (M.J.cut_band d).idem _
      have le := le_of_not_gt rd
      have c := M.J.cut_comm (XuGap.energySymbol_bounded r) d
      have z : M.J.cut r * M.J.cut d = M.J.cut d := c.eq.trans (M.J.nested le)
      exact DFunLike.congr_fun z x
    have z := DFunLike.congr_fun (M.J.nested hd.le) x
    rw [ContinuousLinearMap.mul_apply, below] at z
    exact z
  obtain ⟨a, ha, ad, different⟩ := diff
  have choose : ∃ x : T.H, M.J.cut d x ≠ M.J.cut a x := by
    by_contra! no
    exact different (ContinuousLinearMap.ext fun x => (no x).symm)
  obtain ⟨x, hx⟩ := choose
  let y := M.J.cut d x - M.J.cut a x
  have nz : y ≠ 0 := sub_ne_zero.mpr hx
  have yd : M.J.cut d y = y := by
    have c := M.J.cut_comm (XuGap.energySymbol_bounded d) a
    have z : M.J.cut d * M.J.cut a = M.J.cut a := c.eq.trans (M.J.nested ad.le)
    dsimp only [y]
    rw [map_sub, (M.J.cut_band d).idem, show M.J.cut d (M.J.cut a x) = M.J.cut a x from
      DFunLike.congr_fun z x]
  have ya : M.J.cut a y = 0 := by
    dsimp only [y]
    rw [map_sub, (M.J.cut_band a).idem, show M.J.cut a (M.J.cut d x) = M.J.cut a x from
      DFunLike.congr_fun (M.J.nested ad.le) x, sub_self]
  let v := (‖y‖⁻¹ : ℂ) • y
  have vd : M.J.cut d v = v := by unfold v; rw [map_smul, yd]
  have vl : v ∈ T.U.low d := by
    rw [← WardProof.Goal.cut_low M.toBase d]
    exact ⟨v, vd⟩
  have sm := (Proof.LowEnergy Proof.SymbolBound T.H T.U h.spectrum d
    ((edge_pos h M).trans hd).le).2.1 vl
  refine ⟨a, ha, ad, ⟨v, sm⟩, ?_, ?_, vd⟩
  · change ‖v‖ = 1
    unfold v
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  · change M.J.cut a v = 0
    unfold v
    rw [map_smul, ya, smul_zero]

#print axioms GoT.Physical.shell
end GoT.Physical
