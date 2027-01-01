import ChargeLimit.JointLaw.Axial

/-! The transverse faces use only links of strictly larger rank, irrespective of their directions. -/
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

lemma far_edge (hx : x ∈ rows N) (ho : priority i e ≤ priority i (marked i x))
    (j : Fin 4) : (fineDisplacement x + unitStep 0,j) ≠ e := by
  have hr := Plaquettes.room hx
  have hn := Plaquettes.next_same (y:=fineDisplacement x) (i:=0) (by omega)
  unfold Plaquettes.next at hn
  exact later (by omega) (by omega) (Plaquettes.rise (by omega)) (rank_le ho) _

lemma corner_edge (hx : x ∈ rows N) (ho : priority i e ≤ priority i (marked i x))
    (hk : k ≠ 0) (j : Fin 4) :
    (fineDisplacement x + unitStep 0 + unitStep k,j) ≠ e := by
  have hr := Plaquettes.room hx
  have hn := Plaquettes.next_same (y:=fineDisplacement x) (i:=0) (by omega)
  unfold Plaquettes.next at hn
  have hh := Plaquettes.rise (y:=fineDisplacement x) (i:=0) (by omega)
  have hs := Plaquettes.rise (y:=fineDisplacement x + unitStep 0) (i:=k)
    (by rw [Bulk.fixed_coord _ hk]; exact Plaquettes.room_side _ _)
  exact later (by omega) (by rw [Bulk.fixed_coord _ hk.symm]; omega)
    (hh.trans hs) (rank_le ho) _

lemma far_fixed (hx : x ∈ rows N) (ho : priority i e ≤ priority i (marked i x))
    (hj : j ≠ 0) (hk : k ≠ 0) (g : SU2) (U : GaugeField (N*2)) :
    plaquette (mirror (changeAt e g U)) (base (fineDisplacement x)) j k =
      plaquette (mirror U) (base (fineDisplacement x)) j k := by
  rw [across _ _ hj hk,across _ _ hj hk]
  simp only [plaquette,miss (far_edge hx ho _),miss (corner_edge hx ho hj _),
    miss (corner_edge hx ho hk _)]

end ChargeLimit.JointLaw
