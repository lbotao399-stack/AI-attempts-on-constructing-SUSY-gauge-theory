import BoundaryWords.SeaGrid

/-! Transfer at the original denominator, for a common choice of the reference mass. No absolute bound on the size of the positive matrix is needed. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

theorem SeaGrid.ratio (h : SeaGrid D i N μ W r m u d)
    (hn : EvenBox (tr.size i N)) (hr : 0 < r) :
    ‖vacuumRatio tr i N (tr.β i N) u d - 1‖ ≤ r := by
  obtain ⟨p,b,_,hd,t,_⟩ := h
  have e := sea_near hn (good_one _) p b hd
    (mul_pos hr (norm_pos_iff.mpr (denominatorA_nz tr i N))) t
  rw [sharp_one] at e
  rw [vacuumRatio,div_sub_one (denominatorA_nz tr i N),norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))]
  exact e

theorem SeaGrid.entry (h : SeaGrid D i N μ W r m u d)
    (hn : EvenBox (tr.size i N)) (hr : 0 < r) (x y : Fin k) :
    ‖shiftMatrix D i N μ W x y - vacuumRatio tr i N (tr.β i N) u d *
      (faceGrid D i N μ W u d x y - changes D i N μ W u d x y)‖ ≤ r := by
  have g := packet_good D i N μ (W x) (W y)
  obtain ⟨p,b,_,hd,_,t⟩ := h
  have e := sea_near hn g p b hd (mul_pos hr (norm_pos_iff.mpr (denominatorA_nz tr i N))) (t x y)
  rw [same_start hn]
  change ‖rawMatrix D i N μ W x y / denominatorA tr i N - _‖ ≤ _
  rw [original_entry,meanGrid,responseGrid,local_integral hn g,sub_sub_cancel,
    vacuumRatio,div_mul_div_comm,mul_comm _ (nearRead _ _ _ _ (packet _ _ _ _ _ _)),
    mul_div_mul_right _ _ (near_ne hn _ _ _ _),← sub_div,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N)),norm_sub_rev]
  exact e

theorem SeaGrid.form (h : SeaGrid D i N μ W r m u d)
    (hn : EvenBox (tr.size i N)) (hr : 0 < r) (h1 : r ≤ 1) (hg : Gram (faceGrid D i N μ W u d))
    (c : Fin k → ℂ) (v : upperTest (changes D i N μ W u d) c r) :
    CloseForm (shiftMatrix D i N μ W) c ((price c+2)*r) := by
  obtain ⟨a,ha,he⟩ := vacuumRatio_real hn (tr.β i N) u d
  have j := h.ratio hn hr
  rw [he,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at j
  have t : a ≤ 2 := by linarith [le_abs_self (a-1)]
  refine close_above hg ha.le t ?_ c v
  intro x y
  rw [← he]
  exact h.entry hn hr x y

#print axioms BoundaryWords.SeaGrid.ratio
#print axioms BoundaryWords.SeaGrid.entry
#print axioms BoundaryWords.SeaGrid.form

end BoundaryWords
end
