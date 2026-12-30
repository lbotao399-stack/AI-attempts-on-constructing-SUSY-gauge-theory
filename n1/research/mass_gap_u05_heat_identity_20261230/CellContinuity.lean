import ThermalWords.Density

/-! Continuity of local densities and the residual action on the entire compact configuration space. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}

theorem reduced_cont (n : ℕ) [NeZero n] :
    Continuous fun U : Config n => reduced (wilsonH U) :=
  continuous_const.smul (continuous_const.sub (wilsonH_continuous.pow 2))

theorem harmonic_cont (n : ℕ) [NeZero n] :
    ∀ k, Continuous fun U : Config n => harmonic (wilsonH U) k
  | 0 => continuous_const
  | 1 => reduced_cont n
  | k+2 => (continuous_const.smul ((reduced_cont n).mul (harmonic_cont n (k+1)))).sub
      (harmonic_cont n k)

theorem mode_cont (k : ℕ) (x : Site n) : Continuous (modeCell k x) := by
  exact continuous_finset_sum _ fun i _ =>
    Complex.continuous_re.comp ((harmonic_cont n k).matrix_elem (x,i) (x,i))

theorem cell_cont (d : ℕ) (x : Site n) : Continuous (cutCell d x) := by
  exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (mode_cont _ x))

theorem square_cont (x : Site n) : Continuous (squareCell x) := by
  apply continuous_finset_sum
  intro μ _
  apply continuous_finset_sum
  intro ν _
  by_cases t : μ < ν
  · simp only [if_pos t]
    exact (traceReal_continuous.comp (plaquette_continuous x μ ν)).div_const 2
  · simp [t,continuous_const]

theorem density_cont (β β' u : ℝ) (d : ℕ) (x : Site n) : Continuous (actionCell β β' u d x) :=
  (continuous_const.mul (square_cont x)).add (continuous_const.mul (cell_cont d x))

theorem cut_cont (n : ℕ) [NeZero n] (β β' u : ℝ) (d : ℕ) :
    Continuous (actionCut (n:=n) β β' u d) := by
  change Continuous fun U : Config n => actionCut β β' u d U
  simp only [action_cells]
  exact continuous_finset_sum _ fun i _ => density_cont _ _ _ _ i

#print axioms ThermalWords.reduced_cont
#print axioms ThermalWords.harmonic_cont
#print axioms ThermalWords.mode_cont
#print axioms ThermalWords.cell_cont
#print axioms ThermalWords.square_cont
#print axioms ThermalWords.density_cont
#print axioms ThermalWords.cut_cont

end ThermalWords
end
