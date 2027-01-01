import ChargeLimit.JointLaw.Reframe

/-! The offset correction aligns a marked site with the desired origin modulo a coarse displacement. -/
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

lemma disp_reflect (x : Paper.Lattice N) :
    reflect (fineDisplacement x) = fineDisplacement (reflect x) := by
  have h : -fineDisplacement x = fineDisplacement (-x) := by
    apply add_left_cancel (a:=fineDisplacement x)
    rw [← Plaquettes.add_disp,add_neg_cancel,add_neg_cancel,Plaquettes.zero_disp]
  funext i
  by_cases hi : i = 0
  · change (if i = 0 then -fineDisplacement x i else _) = _
    rw [if_pos hi,← Pi.neg_apply,h]
    simp [fineDisplacement,reflect,hi]
  simp [fineDisplacement,reflect,hi]

lemma offset (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice (N*2)) (x : Paper.Lattice N) :
    place σ (y + unitStep (σ 0)) (base (fineDisplacement x)) =
      y + fineDisplacement (axes σ N (reflect x)) := by
  have he (w : Paper.Lattice (N*2)) :
      place σ (y + unitStep (σ 0)) w = place σ y w + unitStep (σ 0) :=
    (add_assoc _ _ _).symm
  rw [he,← Plaquettes.place_step,base,forward,sub_add_cancel,
    disp_reflect,Plaquettes.even_place]

abbrev Fan := Face → SU2

def starAt (y : Paper.Lattice N) (V : GaugeField N) : Fan :=
  fun q => plaquette V y q.val.1 q.val.2

def cluster (σ : Equiv.Perm (Fin 4)) (w : Paper.Lattice N) (V : GaugeField N) : Fan :=
  fun q => plaquette (mirror V) (base w) (σ.symm q.val.1) (σ.symm q.val.2)

lemma cluster_eq (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice (N*2)) (x : Paper.Lattice N)
    (U : GaugeField (N*2)) :
    cluster σ (fineDisplacement x) (reframe σ y U) =
      starAt y (move (axes σ N (reflect x)) U) := by
  funext q
  rw [cluster,reframe,mirror_invol,Plaquettes.frame_loop,offset,σ.apply_symm_apply,
    σ.apply_symm_apply,starAt,Plaquettes.move,plaquette_translate]

end ChargeLimit.JointLaw
