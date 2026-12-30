import SectorRunning.Subtract

/-! One fixed continuation for all scales and the exact connected subtraction in the sector. -/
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

abbrev AnalyticPair := (Fin 2 → Fin 4 → ℂ) → ℂ

structure PairData (T : Theory) (V : Six → T.L) where
  G : Six → Six → AnalyticPair
  cont : ∀ p q, Continues T ![V p,V q] (G p q)
  v : Six → ℂ
  means : ∀ p h, mean T (T.field (V p) h) = v p * ∫ x, h x

variable {V : Six → T.L}

def PairData.F (a : PairData T V) (p q : Six) : AnalyticPair :=
  fun z => a.G p q z - a.v p * a.v q

theorem PairData.connected (a : PairData T V) (p q : Six) :
    Connected T (V p) (V q) (a.F p q) :=
  (a.cont p q).connected (a.means p) (a.means q)

def pairAt (A : Six → Six → AnalyticPair) (x y : ℝ) : Mat :=
  Matrix.of fun p q => A p q (euclid ![timePoint x,timePoint y])

def PairData.values (a : PairData T V) (d x y : ℝ) : Mat :=
  normalize d (pairAt a.G x y)

theorem PairData.remove (a : PairData T V) {d x y : ℕ → ℝ} (hd : Tendsto d atTop (𝓝[>] 0))
    {M : Mat} (h : Tendsto (fun n => a.values (d n) (x n) (y n)) atTop (𝓝 M)) :
    Tendsto (fun n => normalize (d n) (pairAt a.F (x n) (y n))) atTop (𝓝 M) :=
  subtract_limit (A := fun n => pairAt a.G (x n) (y n)) hd h
    (Matrix.of fun p q => a.v p * a.v q)

#print axioms SectorRunning.AnalyticPair
#print axioms SectorRunning.PairData
#print axioms SectorRunning.PairData.F
#print axioms SectorRunning.PairData.connected
#print axioms SectorRunning.pairAt
#print axioms SectorRunning.PairData.values
#print axioms SectorRunning.PairData.remove

end SectorRunning
end
