import ChargeLimit.Plaquettes.Next

/-! The doubled square uses the same starting pivot as a fine square. The other seven links are unaffected by the current and earlier pivots. -/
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

def side (V : GaugeField N) (x : Paper.Lattice N) (i : Fin 4) :=
  V (x,i) * V (next x i,i)

def doubled (V : GaugeField N) (x : Paper.Lattice N) (i j : Fin 4) :=
  side V x i * side V (twice x i) j * (side V x j * side V (twice x j) i)⁻¹

lemma doubled_cont (x : Paper.Lattice N) (i j : Fin 4) :
    Continuous (fun V : GaugeField N => doubled V x i j) := by
  unfold doubled side
  fun_prop

lemma coarse (U : GaugeField (N*2)) (x : Paper.Lattice N) (i j : Fin 4) :
    plaquette (fermionLinks U) x i j = doubled U (fineSite x) i j := by
  simp only [plaquette,fermionLinks,site_twice]
  rfl

lemma above {z : Paper.Lattice (N*2)}
    (hl : (y 0).val+1 < (N*2:ℕ+).val) (hu : (z 0).val+1 < (N*2:ℕ+).val)
    (hh : Bulk.height y < Bulk.height z) (ho : rank e ≤ rank (y,i)) : (z,i) ≠ e := by
  rintro rfl
  have hr : rank (y,i) < rank (z,i) := Prod.Lex.lt_iff.mpr
    (Or.inr ⟨by simp only [rank,ofLex_toLex,(available hl).2,(available hu).2],hh⟩)
  exact hr.not_ge ho

lemma axial_side (he : e ∈ pivots (N*2)) (hz : (y 0).val+2 < (N*2:ℕ+).val)
    (g : SU2) (U : GaugeField (N*2)) :
    side (changeAt e g U) y 0 = side U y 0 := by
  have ht := next_same (y:=y) (i:=0) (by omega)
  rw [side,miss (axial (y:=y) (by omega) he),
    miss (axial (y:=next y 0) (by omega) he)]
  rfl

end ChargeLimit.Plaquettes
