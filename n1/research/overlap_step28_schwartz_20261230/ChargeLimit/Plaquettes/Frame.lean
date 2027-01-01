import ChargeLimit.Plaquettes.Increase

/-! Permuting the fine axes and moving the origin preserves unweighted Haar. No rotational invariance of the signed law is needed. -/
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
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

def axes (σ : Equiv.Perm (Fin 4)) (N : ℕ+) : Equiv.Perm (Paper.Lattice N) :=
  σ.arrowCongr (Equiv.refl _)

def place (σ : Equiv.Perm (Fin 4)) (x : Paper.Lattice N) :=
  (axes σ N).trans (Equiv.addRight x)

def frame (σ : Equiv.Perm (Fin 4)) (x : Paper.Lattice N) (V : GaugeField N) : GaugeField N :=
  fun e => V (place σ x e.1,σ e.2)

lemma frame_preserving (σ : Equiv.Perm (Fin 4)) (x : Paper.Lattice N) :
    MeasurePreserving (frame σ x) (gaugeMeasure N) (gaugeMeasure N) := by
  let o := Equiv.prodCongr (place σ x) σ
  have hp := measurePreserving_piCongrLeft (α:=fun _ : Edge N => SU2)
    (fun _ => haar) o.symm
  convert hp using 1
  · funext U e
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
    simp
    rfl
  all_goals rfl

lemma frame_cont (σ : Equiv.Perm (Fin 4)) (x : Paper.Lattice N) : Continuous (frame σ x) :=
  continuous_pi fun e => continuous_apply (place σ x e.1,σ e.2)

lemma even_place (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice (N*2)) (x : Paper.Lattice N) :
    place σ y (fineDisplacement x) = y + fineDisplacement (axes σ N x) :=
  add_comm _ _

end ChargeLimit.Plaquettes
