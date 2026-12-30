import SectorFourth.Word

/-! Two dilation sequences with distinct logarithms on one set of indices. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

structure Levels where
  d : Bool → ℕ → ℝ
  unit : ∀ i n, 0 < d i n ∧ d i n < 1
  small : ∀ i, Tendsto (d i) atTop (𝓝 0)
  ratio : Tendsto (fun n => d true n / d false n) atTop (𝓝 0)
  logs : Tendsto (fun n => Real.log (1 / d false n) / Real.log (1 / d true n))
    atTop (𝓝 (1 / 2))

theorem Levels.right (l : Levels) (a : Bool) :
    Tendsto (l.d a) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨l.small a,Eventually.of_forall fun n => (l.unit a n).1⟩

def Levels.sub (l : Levels) {p : ℕ → ℕ} (h : Tendsto p atTop atTop) : Levels where
  d a n := l.d a (p n)
  unit a n := l.unit a (p n)
  small a := (l.small a).comp h
  ratio := l.ratio.comp h
  logs := l.logs.comp h

theorem Levels.moving (l : Levels) (n : ℕ) :
    l.d false n * (1 + l.d true n / l.d false n) = l.d false n + l.d true n := by
  have hn := (l.unit false n).1.ne'
  field_simp

#print axioms SectorRunning.Levels
#print axioms SectorRunning.Levels.right
#print axioms SectorRunning.Levels.sub
#print axioms SectorRunning.Levels.moving

end SectorRunning
end
