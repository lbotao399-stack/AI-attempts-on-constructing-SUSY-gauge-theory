import ChargeLimit.Plaquettes.Wide

/-! The compatibility of coarse and fine pivots is literal and holds before taking the trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}

lemma far_side (hi : i ≠ 0) (h : (y 0).val+3 < (N*2:ℕ+).val)
    (hj : (y i).val+1 < (N*2:ℕ+).val) (ho : rank e ≤ rank (y,i))
    (g : SU2) (U : GaugeField (N*2)) :
    side (changeAt e g U) (twice y 0) i = side U (twice y 0) i := by
  have ha := twice_same (y:=y) (i:=0) (by omega)
  have hb : (twice y 0 i).val + 1 < (N*2:ℕ+).val := by rwa [twice_other _ hi]
  have hc := two_up (y:=y) (i:=0) (by omega)
  have hd := hc.trans (rise hb)
  rw [side,miss (above (by omega) (by omega) hc ho),
    miss (above (z:=next (twice y 0) i) (by omega) (by rw [next_other _ hi.symm]; omega) hd ho)]
  rfl

lemma wide_move (he : e ∈ pivots (N*2)) (hi : i ≠ 0)
    (h : (y 0).val+3 < (N*2:ℕ+).val) (hj : (y i).val+1 < (N*2:ℕ+).val)
    (ho : rank e ≤ rank (y,i)) (g : SU2) (U : GaugeField (N*2)) :
    doubled (changeAt e g U) y i 0 =
      changeAt e g U (y,i) * U (next y i,i) * side U (twice y i) 0 *
        (side U y 0 * side U (twice y 0) i)⁻¹ := by
  rw [doubled,far_side hi h hj ho,axial_side he (by rw [twice_other _ hi.symm]; omega),
    axial_side he (by omega),side,miss (above (z:=next y i) (by omega)
      (by rw [next_other _ hi.symm]; omega) (rise hj) ho)]

end ChargeLimit.Plaquettes
