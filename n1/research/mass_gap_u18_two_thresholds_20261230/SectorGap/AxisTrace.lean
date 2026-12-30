import SectorGap.AxisFill
import SectorGap.AxisLift

/-!
# The three observations and Ward identity determine the selected kernel

The names are used through the existing read map. The labels in the
other 33 entries are the same ones used in the original finite law.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
    {n : Names} {tr : Trajectory} {R : Renormalization tr} {s : Selection R}

def labels (T : Theory) := channels T.φ T.φb T.R

theorem read_labels (h : HasNames n M) (a : Fin 6) :
    M.read (list n a) = labels M.T a := by
  fin_cases a
  · exact h.φ
  · exact h.φb
  · exact h.R 0
  · exact h.R 1
  · exact h.R 2
  · exact h.R 3

theorem read_entry (B : Built S G o M) (h : HasNames n M)
    (a b : Fin 6) {d : ℝ} (hd : 0 < d) :
    kernel G (list n) a b d =
      entry (kernelOf G M B.onto) d (labels M.T a) (labels M.T b) := by
  have e : (fun j => M.read (![list n a,list n b] j)) =
      ![labels M.T a,labels M.T b] := by
    funext j
    fin_cases j
    · exact read_labels h a
    · exact read_labels h b
  rw [kernel,← kernel_read B (apart hd),e]
  rfl

theorem Meets.rate {a b : Fin 6} {z : ℂ} (r : Meets s n a b z)
    (p : PointClauses s.S G o) (B : Built s.S G o M) (h : HasNames n M) :
    Rate (kernelOf G M B.onto) a b (labels M.T a) (labels M.T b) z := by
  refine (r.extract p).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [read_entry B h a b hd]

theorem Readings.trace {u : Leading} (r : Readings s n u)
    (p : PointClauses s.S G o) (B : Built s.S G o M) (h : HasNames n M)
    (cl : Clauses M.T (kernelOf G M B.onto)) (c : ChiralLabelsT M.T)
    (m : Mirror M.T (kernelOf G M B.onto)) {ξ : ℂ} (q : LatticeDag.Ring.TwoPoint M.T ξ)
    (cross : Rate (kernelOf G M B.onto) 0 2 M.T.φ (M.T.R 0) 0) :
    Trace G (list n) u.matrix := by
  have t : Seen M.T (kernelOf G M B.onto) u :=
    ⟨r.scalar.rate p B h,r.time.rate p B h,r.space.rate p B h,cross⟩
  intro a b
  refine Tendsto.congr' ?_ (t.fill cl c m (fun _ hd => chiral_entry B q hd) a b)
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [read_entry B h a b hd]
  rfl

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.read_labels
#print axioms SectorGap.AxisTest.read_entry
#print axioms SectorGap.AxisTest.Meets.rate
#print axioms SectorGap.AxisTest.Readings.trace
