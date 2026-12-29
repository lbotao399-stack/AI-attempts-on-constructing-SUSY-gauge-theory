import EnergyActive
import TheoryShell

/-!
# A smooth unit vector in any interval above the threshold

The normalization argument follows GoT.Physical.shell. Both endpoints here
are prescribed in advance, using strict growth of the spectral cuts.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward GoT.Physical
variable {T : Theory}

theorem band (h : SYM T) (M : Model T) {a d : ℝ} (ha : threshold T ≤ a) (ad : a < d) :
    ∃ v : T.U.smooth, ‖(v : T.H)‖ = 1 ∧ M.J.cut a v = 0 ∧ M.J.cut d v = v := by
  classical
  have different := Ne.symm (active h M ha ad)
  have hd := ((calibrated h).1.trans_le ha).trans ad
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
    hd.le).2.1 vl
  refine ⟨⟨v, sm⟩, ?_, ?_, vd⟩
  · change ‖v‖ = 1
    unfold v
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  · change M.J.cut a v = 0
    unfold v
    rw [map_smul, ya, smul_zero]

#print axioms GoT.Energy.band
end GoT.Energy
