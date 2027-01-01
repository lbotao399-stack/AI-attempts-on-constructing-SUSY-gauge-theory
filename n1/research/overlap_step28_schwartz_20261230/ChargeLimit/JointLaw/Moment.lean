import ChargeLimit.JointLaw.Size
import ChargeLimit.PlaquetteTranslate

/-! The massless six-by-six color contraction in the fine gauge variables agrees with the retained Gram block. -/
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
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}
variable {w : Face → ℝ}

open Matrix

def cross (p q : Face) (X : Fan) := ∑ b, component (X p) b * component (X q) b

lemma cross_cont (p q : Face) : Continuous (cross p q) := by
  have ht (j : Face) (b : Fin 3) : Continuous (fun X : Fan => component (X j) b) :=
    (Plaquette.component_cont b).comp (continuous_apply j)
  exact continuous_finsetSum _ fun _ _ => (ht _ _).mul (ht _ _)

def moment (β : ℝ) (c : SU2 → ℝ) (y : Paper.Lattice (N*2)) : Matrix Face Face ℝ :=
  Matrix.of fun p q => mean β c (observe (cross p q) y)

lemma moment_apply (β : ℝ) (c : SU2 → ℝ) (y : Paper.Lattice (N*2)) (p q : Face) :
    moment β c y p q = mean β c (observe (cross p q) y) := rfl

lemma gram (β : ℝ) (hc : IsCutoff c) (x : Paper.Lattice N) (p q : Face) :
    Plaquette.gram N β c (x,p) (x,q) = moment β c (fineSite x) p q := by
  rw [Plaquette.gram_apply,Haar.mean,
    ← Haar.transfer (Plaquette.entry_cont (x,p) (x,q)) β hc,← Haar.mass_eq N β hc]
  simp only [Plaquette.entry_formula,if_true]
  rfl

theorem block (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    Plaquette.block N β c = moment β c (fineSite (0:Paper.Lattice N)) :=
  Matrix.ext fun p q => gram β hc _ p q

lemma symmetric (β : ℝ) (c : SU2 → ℝ) (y : Paper.Lattice (N*2)) (p q : Face) :
    moment β c y p q = moment β c y q p := by
  have he : cross p q = cross q p := funext fun X =>
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [moment_apply,moment_apply,he]

end ChargeLimit.JointLaw
