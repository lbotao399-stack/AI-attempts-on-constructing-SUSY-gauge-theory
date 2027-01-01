import ChargeLimit.JointLaw.Offset

/-! Break ties in the peeling order so the one selected transverse edge precedes the other edges in its row. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}

def priority (i : Fin 4) (e : Edge N) : (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (rank e,if e.2 = i then 0 else 1)

lemma rank_le (ho : priority i e ≤ priority i f) : rank e ≤ rank f := by
  rcases Prod.Lex.le_iff.mp ho with h|h
  · exact le_of_lt h
  exact le_of_eq h.1

lemma different (hy : dir y = 0) (hj : j ≠ i) (ho : priority i e ≤ priority i (y,i)) :
    (y,j) ≠ e := by
  rintro rfl
  rcases Prod.Lex.le_iff.mp ho with h|h
  · change rank (y,j) < rank (y,i) at h
    simp only [rank,hy,Bulk.phase,not_lt_of_ge (Fin.zero_le _),if_false,lt_self_iff_false] at h
  have hh := h.2
  simp [priority,hj] at hh

lemma later {z : Paper.Lattice (N*2)}
    (hl : (y 0).val+1 < (N*2:ℕ+).val) (hu : (z 0).val+1 < (N*2:ℕ+).val)
    (hh : Bulk.height y < Bulk.height z) (ho : rank e ≤ rank (y,i)) (j : Fin 4) :
    (z,j) ≠ e := by
  rintro rfl
  have hr : rank (y,i) < rank (z,j) := Prod.Lex.lt_iff.mpr
    (Or.inr ⟨by simp only [rank,ofLex_toLex,(Plaquettes.available hl).2,(Plaquettes.available hu).2,
      Bulk.phase,not_lt_of_ge (Fin.zero_le _),if_false],hh⟩)
  exact hr.not_ge ho

end ChargeLimit.JointLaw
