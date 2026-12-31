import ChargeLimit.EquationSegment
import ChargeLimit.HaarLiteral

/-! The two ways to expose the coarse gauge field under the original product Haar. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

def slot (r : Bool) (N : ℕ+) : Edge N ↪ Edge (N*2) :=
  ⟨spot r,fun _ _ h => (spot_eq_iff.mp h).2⟩

lemma other (r : Bool) (e : Edge N) : spot (!r) e ∉ range (slot r N) := by
  rintro ⟨l,h⟩
  have k := (spot_eq_iff.mp h).1
  cases r <;> contradiction

def chart : Bool → (N : ℕ+) → Haar.Chart (Edge N) (Edge (N*2))
  | true, N => Haar.coarse N
  | false, N => {
    slot := slot false N
    L := fun _ => 1
    R := fun U l => U (spot true l)
    left_cont := continuous_const
    right_cont := continuous_pi fun _ => continuous_apply _
    fixed := fun h => ⟨rfl,funext fun l => h _ (other false l)⟩ }

theorem read (r : Bool) (N : ℕ+) : (chart r N).read = fermionLinks (N:=N) := by
  cases r
  · funext U e
    change 1 * U (spot false e) * U (spot true e) = _
    rw [one_mul]
    rfl
  exact Haar.coarse_eq N

def fill (r : Bool) (H : GaugeField (N*2)) (V : GaugeField N) :=
  (chart r N).fill H V

theorem fill_law (r : Bool) (N : ℕ+) :
    MeasurePreserving (fun p : GaugeField (N*2) × GaugeField N => fill r p.1 p.2)
      ((gaugeMeasure (N*2)).prod (gaugeMeasure N)) (gaugeMeasure (N*2)) :=
  (chart r N).fill_law

lemma fill_cont (r : Bool) (N : ℕ+) :
    Continuous (fun p : GaugeField (N*2) × GaugeField N => fill r p.1 p.2) :=
  (chart r N).fill_cont

private lemma section_aux {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y → X} (hf : Continuous (fun p : X × Y => f p.1 p.2)) (y : Y) :
    Continuous (fun x => f x y) :=
  hf.comp (continuous_id.prodMk (continuous_const (y:=y)))

lemma section_cont (r : Bool) (V : GaugeField N) :
    Continuous (fun H => fill r H V) :=
  section_aux (f:=fill r) (fill_cont r N) V

theorem links (r : Bool) (H : GaugeField (N*2)) (V : GaugeField N) :
    fermionLinks (fill r H V) = V := by
  rw [← read r N]
  exact (chart r N).read_fill H V

theorem recover (r : Bool) (U : GaugeField (N*2)) :
    fill r U (fermionLinks U) = U := by
  rw [← read r N]
  exact (chart r N).fill_read U

lemma away (r : Bool) (H : GaugeField (N*2)) (V : GaugeField N)
    (l : Edge (N*2)) (hl : l ∉ range (slot r N)) : fill r H V l = H l := by
  cases r
  · exact (chart false N).away H V _ hl
  exact (chart true N).away H V _ hl

end ChargeLimit.Push
