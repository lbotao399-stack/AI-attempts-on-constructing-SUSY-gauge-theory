import SeaFrames.Slope

/-! Endpoint changes act on a whole open walk, including repeated edges and winding. The argument uses the original product Haar law. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {n : ℕ} [NeZero n] {x y : Site n}
variable (p : Walk x y) (a : Fin 3)

open scoped Function

omit [NeZero n] in
def endChange (y : Site n) (u : SU2) : Frames n :=
  fun z => if z = y then u⁻¹ else 1

theorem right_change (hne : x ≠ y) (u : SU2) (U : Config n) :
    readPath (gauge (endChange y u) U) p = readPath U p * u := by
  rw [endpoints]
  simp [endChange,hne]

def entry (b : Fin 3) (U : Config n) : ℝ := adjColor (readPath U p) a b

theorem entry_meas (b : Fin 3) : Measurable (entry p a b) :=
  ((ActualU1SourceWellDefinedU01.adjColor_continuous a b).comp (read_cont p)).measurable

def cut : Set (Config n) := {U | entry p a 0 U = 0 ∧ entry p a 1 U ≠ 0}

theorem cut_meas : MeasurableSet (cut p a) :=
  (measurableSet_eq_fun (entry_meas p a 0) measurable_const).inter
    (measurableSet_eq_fun (entry_meas p a 1) measurable_const).compl

theorem cuts_disjoint (hne : x ≠ y) :
    Pairwise (Disjoint on fun i : ℕ => gauge (endChange y (sweep i)) ⁻¹' cut p a) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro U hi hj
  simp only [Set.mem_preimage, cut, Set.mem_setOf_eq, entry, right_change p hne] at hi hj
  exact hi.2 (transverse (by positivity) (by positivity) (by exact_mod_cast hij) hi.1 hj.1)

#print axioms XuGap.SeaFrames.endChange
#print axioms XuGap.SeaFrames.right_change
#print axioms XuGap.SeaFrames.entry
#print axioms XuGap.SeaFrames.entry_meas
#print axioms XuGap.SeaFrames.cut
#print axioms XuGap.SeaFrames.cut_meas
#print axioms XuGap.SeaFrames.cuts_disjoint

end XuGap.SeaFrames
