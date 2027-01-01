import ChargeLimit.Plaquettes.Rows

/-! On the chosen strip all axial edges except the last are tree links. The transverse pivot has a common rank formula. -/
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

lemma available (h : (y 0).val+1 < (N*2:ℕ+).val) :
    y ≠ Bulk.corner (N*2) ∧ dir y = 0 := by
  have hv : y ≠ Bulk.corner (N*2) := by
    intro he
    rw [he,Bulk.corner,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at h
    omega
  exact ⟨hv,le_antisymm (Bulk.first hv h) (Fin.zero_le _)⟩

lemma room (hx : x ∈ rows N) :
    (fineDisplacement x 0).val + 3 < (N*2:ℕ+).val := by
  have h := row.mp hx
  rw [even,PNat.mul_coe]
  norm_num
  omega

lemma sites (hx : x ∈ rows N) (hi : i ≠ 0) : (fineDisplacement x,i) ∈ pivots (N*2) := by
  have he := room hx
  obtain ⟨hn,hd⟩ := available (y:=fineDisplacement x) (by omega)
  exact pivot.mpr ⟨hn,by simpa only [hd]⟩

lemma axial (h : (y 0).val+1 < (N*2:ℕ+).val) (he : e ∈ pivots (N*2)) : (y,0) ≠ e := by
  rintro rfl
  exact (pivot.mp he).2 (available h).2.symm

lemma rise (h : (y i).val+1 < (N*2:ℕ+).val) :
    Bulk.height y < Bulk.height (y + unitStep i) := by
  have he : ((y + unitStep (N:=N*2) i : Paper.Lattice (N*2)) i).val =
      (y i).val + 1 := by
    rw [Pi.add_apply,unitStep,Pi.single_eq_same,ZMod.val_add,
      ZMod.val_one'' (show (N*2:ℕ+).val ≠ 1 by omega),Nat.mod_eq_of_lt h]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,by rw [he]; omega⟩
  by_cases hj : j = i
  · rw [hj,he]
    omega
  rw [Bulk.fixed_coord _ hj]

end ChargeLimit.Plaquettes
