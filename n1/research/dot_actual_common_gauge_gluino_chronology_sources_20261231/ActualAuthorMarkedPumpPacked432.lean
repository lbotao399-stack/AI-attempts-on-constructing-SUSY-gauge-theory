import YM.CF.Vp929.Contour.Halo
import YM.CF.Vp929.Pre.Ambit
import YM.CF.Pith.Pole

/-! Direct positive author pump receiver. A stronger Marked receipt for the
same physical Cusp implies Packed at the actual prominence exponent. This does
not turn a Marked price of cone_f into a price of the different Pre_A pump. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Py.Rate
open YM Lattice RG Skye Cube Vow
open scoped Classical BigOperators

theorem actualAuthorMarkedPumpPacked432 {n : Side} {P : BudgetPoint}
    {h δ : ℝ} {K : Cusp n} (hh : 0 ≤ h)
    (hm : Marked P h (P.supportExponent+1+1+1) K δ) :
    Packed P h (Cash.prominence P) K δ := by
  obtain ⟨I,hI,hRoot⟩ := hm
  have hnon (X : Aura n) (D : Support (More n)) (hD : D ∈ fullD X) :
      0 ≤ I X D := (hI X D hD).wage hh
  have hpos : 0 ≤ hymn I := by
    intro X
    exact Finset.sum_nonneg (fun D hD => hnon X D hD)
  refine ⟨hymn I,⟨hpos, ?_⟩, ?_⟩
  · intro X D hD hsub
    have hd : D ∈ fullD X := by simp [fullD,hD,hsub]
    exact (hI X D hd).big (Finset.single_le_sum (fun D hD => hnon X D hD) hd)
  · intro x
    exact (YM.CF.Larch.tall_m (k:=P.B) (hymn I) hpos
      (show Cash.prominence P ≤ P.supportExponent+1+1+1 by
        unfold Cash.prominence
        linarith) x).trans (hRoot x)

end YM.CF.Py.Rate
