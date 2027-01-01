import FrameRotations.Gauge

/-! A single fixed column determines every possible normalization to relative error tending to zero. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T}

theorem calibration (h : F.Free3) :
    Tendsto (fun i => F.c i * reading (forget F) i) atTop (𝓝 1) := by
  obtain ⟨v,t,u⟩ := h.δb 1 6 id _ _ tendsto_id (F.lift 6 id ChiralAlignment.y)
  have eq : (fun i => -ChiralAlignment.pick (F.J 7 i (v i))) =
      (fun i => F.c i * reading (forget F) i) :=
    funext fun i => read_value (C := forget F) (h.c_ne i) (v i) (t i)
  have a := (ChiralAlignment.pick.continuous_of_finiteDimensional.continuousAt.tendsto.comp u).neg
  rw [← eq]
  have b : -ChiralAlignment.pick (freeM.δb 6 1 ChiralAlignment.y) = 1 :=
    (congrArg Neg.neg ChiralAlignment.right_exact).trans (neg_neg (1 : ℂ))
  rw [← b]
  exact a

theorem nonzero (h : F.Free3) : ∀ᶠ i in atTop, reading (forget F) i ≠ 0 := by
  filter_upwards [(calibration h).eventually_ne one_ne_zero] with i a
  exact right_ne_zero_of_mul a

theorem relative (h : F.Free3) :
    Tendsto (fun i => factor (forget F) i / F.c i) atTop (𝓝 1) := by
  have r := (calibration h).inv₀ one_ne_zero
  rw [inv_one] at r
  apply r.congr'
  filter_upwards [nonzero h] with i d
  simp only [factor,if_neg d,mul_inv_rev,div_eq_mul_inv]

end FrameRotations

#print axioms FrameRotations.calibration
#print axioms FrameRotations.nonzero
#print axioms FrameRotations.relative
