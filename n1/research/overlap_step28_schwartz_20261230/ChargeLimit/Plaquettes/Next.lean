import ChargeLimit.Plaquettes.Even

/-! A straight path across one or two cells raises the pivot height as long as the intermediate coordinate has room. -/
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

def next (y : Paper.Lattice N) (i : Fin 4) := y + unitStep i
def twice (y : Paper.Lattice N) (i : Fin 4) := next (next y i) i

lemma next_other (y : Paper.Lattice N) (h : j ≠ i) : next y i j = y j := Bulk.fixed_coord _ h
lemma twice_other (y : Paper.Lattice N) (h : j ≠ i) : twice y i j = y j := by
  rw [twice,next_other _ h,next_other _ h]

lemma next_same (h : (y i).val+1 < (N*2:ℕ+).val) :
    (next y i i).val = (y i).val+1 := by
  rw [next,Pi.add_apply,unitStep,Pi.single_eq_same,ZMod.val_add,
    ZMod.val_one'' (show (N*2:ℕ+).val ≠ 1 by omega),Nat.mod_eq_of_lt h]

lemma twice_same (h : (y i).val+2 < (N*2:ℕ+).val) :
    (twice y i i).val = (y i).val+2 := by
  have hh := next_same (y:=y) (i:=i) (by omega)
  rw [twice,next_same (by omega),hh]

lemma two_up (h : (y i).val+2 < (N*2:ℕ+).val) :
    Bulk.height y < Bulk.height (twice y i) := by
  have hh := next_same (y:=y) (i:=i) (by omega)
  exact lt_trans (rise (y:=y) (i:=i) (by omega))
    (rise (y:=next y i) (i:=i) (by omega))

end ChargeLimit.Plaquettes
