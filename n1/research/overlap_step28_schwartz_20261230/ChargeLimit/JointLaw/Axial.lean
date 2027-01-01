import ChargeLimit.JointLaw.Priority

/-! At the near slice one axial face is sampled by a conjugated left translation. All other axial faces stay fixed. -/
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

lemma front_square (hx : x ∈ rows N) (hj : j ≠ 0) (U : GaugeField (N*2)) :
    plaquette (mirror U) (base (fineDisplacement x)) 0 j =
      (U (fineDisplacement x,0))⁻¹ * square (marked j x) U * U (fineDisplacement x,0) := by
  rw [front _ _ hj,Plaquettes.narrow hx]

lemma tree (hx : x ∈ rows N) (he : e ∈ pivots (N*2)) (g : SU2) (U : GaugeField (N*2)) :
    changeAt e g U (fineDisplacement x,0) = U (fineDisplacement x,0) := by
  have hr := Plaquettes.room hx
  exact miss (Plaquettes.axial (by omega) he) _ _

lemma front_fixed (hx : x ∈ rows N) (hj : j ≠ 0) (he : e ∈ pivots (N*2))
    (hne : (fineDisplacement x,j) ≠ e) (ho : priority i e ≤ priority i (marked i x))
    (g : SU2) (U : GaugeField (N*2)) :
    plaquette (mirror (changeAt e g U)) (base (fineDisplacement x)) 0 j =
      plaquette (mirror U) (base (fineDisplacement x)) 0 j := by
  have hr := Plaquettes.room hx
  have hd := (Plaquettes.available (y:=fineDisplacement x) (by omega)).2
  have hs : rank e ≤ rank (marked j x) := by
    apply (rank_le ho).trans_eq
    simp only [rank,marked,hd,Bulk.phase,not_lt_of_ge (Fin.zero_le _),if_false]
  rw [front_square hx hj,front_square hx hj,tree hx he,marked,
    Bulk.square_fixed he (Plaquettes.sites hx hj) hne.symm hs]

lemma swap (V : GaugeField N) (x : Paper.Lattice N) (i j : Fin 4) :
    plaquette V x i j = (plaquette V x j i)⁻¹ :=
  Forest.loop_swap _ _ _ _

end ChargeLimit.JointLaw
