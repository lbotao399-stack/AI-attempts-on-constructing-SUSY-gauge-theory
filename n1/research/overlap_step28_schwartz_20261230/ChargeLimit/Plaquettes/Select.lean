import ChargeLimit.Plaquettes.WidePivot

/-! Replace any family of the designated squares by physical two-by-two loops. All other pivots retain the fine square. -/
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

def marked (i : Fin 4) (x : Paper.Lattice N) : Edge (N*2) :=
  (fineDisplacement x,i)

lemma marked_inj (N : ℕ+) (i : Fin 4) : Function.Injective (marked (N:=N) i) :=
  fun _ _ h => inj N (Prod.mk.inj h).1

def marks (N : ℕ+) (i : Fin 4) := (rows N).image (marked i)

lemma included (N : ℕ+) (hi : i ≠ 0) : marks N i ⊆ pivots (N*2) := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  exact sites hx hi

def polygon (b : Bool) (U : GaugeField N) (x : Paper.Lattice N) (i j : Fin 4) :=
  if b then doubled U x i j else plaquette U x i j

def select (b : Bool) (i : Fin 4) (e : Edge (N*2)) (U : GaugeField (N*2)) :=
  if e ∈ marks N i then polygon b U e.1 e.2 0 else square e U

lemma select_cont (b : Bool) (i : Fin 4) (e : Edge (N*2)) : Continuous (select b i e) := by
  unfold select polygon
  split_ifs
  · exact doubled_cont _ _ _
  · exact turn_cont _ _ _
  exact Bulk.square_cont _

lemma at_mark (b : Bool) (i : Fin 4) (hx : x ∈ rows N) (U : GaugeField (N*2)) :
    select b i (marked i x) U = polygon b U (fineDisplacement x) i 0 :=
  if_pos (Finset.mem_image_of_mem _ hx)

lemma narrow (hx : x ∈ rows N) (i : Fin 4) (U : GaugeField (N*2)) :
    plaquette U (fineDisplacement x) i 0 = square (marked i x) U := by
  have hr := room hx
  have hh := (available (y:=fineDisplacement x) (by omega)).2
  simp only [square,marked,hh]

end ChargeLimit.Plaquettes
