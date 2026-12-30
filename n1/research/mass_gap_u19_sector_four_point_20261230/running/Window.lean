import SectorRunning.Running
import SectorRunning.Target

/-! The same two smeared values control each point of a time interval, at any common translation. -/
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
variable {V : Six → T.L}

abbrev Smears (X : Type) := Bool → Six → Six → Fin 4 → Bool → X

def Encloses (a : PairData T V) (r d : ℝ) (b : Smears ℂ) : Prop :=
  ∀ (two : Bool) (p q : Six) (i : Fin 4) (x y u : ℝ), y - x = d * u →
    |u - distance two| ≤ r →
    Spectrum r (distance two) u (b two p q i) (quad (a.values d x y) p q i)

def SmearLimit (b : ℕ → Smears ℂ) : Prop :=
  ∀ two p q i side,
    Tendsto (fun n => b n two p q i side) atTop (𝓝 (↑(goal two p q i) : ℂ))

theorem window_limit {a : PairData T V} {r d : ℕ → ℝ} {b : ℕ → Smears ℂ}
    (hs : ∀ n, Encloses a (r n) (d n) (b n)) (hb : SmearLimit b)
    (two : Bool) (x y u : ℕ → ℝ)
    (he : ∀ n, y n - x n = d n * u n) (hw : ∀ n, |u n - distance two| ≤ r n) :
    Tendsto (fun n => a.values (d n) (x n) (y n)) atTop (𝓝 (target two)) :=
  squeeze_matrix (sm := fun n => b n two) (fun n p q i => hs n two p q i _ _ _ (he n) (hw n))
    hw (hb two)

#print axioms SectorRunning.Smears
#print axioms SectorRunning.Encloses
#print axioms SectorRunning.SmearLimit
#print axioms SectorRunning.window_limit

end SectorRunning
end
