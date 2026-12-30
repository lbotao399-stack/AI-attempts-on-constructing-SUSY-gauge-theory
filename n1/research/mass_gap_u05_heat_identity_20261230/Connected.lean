import ThermalWords.LocalComparison

/-! An independent real insertion on a fixed path of link measures. This keeps the interpolation and the marked observable separate. -/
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
variable {M K : Config n → ℝ} {ι : Type} [Fintype ι]

def marked (β : ℝ) (L : Config n → ℝ) (f g : Config n → ℂ) (M : Config n → ℝ) (t : ℝ) :=
  ratio β L (logInsertion M f) g t -
    ratio β L f g t * ratio β L (logInsertion M g) g t

def connected (β : ℝ) (L : Config n → ℝ) (f g : Config n → ℂ) (M : Config n → ℝ) :=
  ∫ t in (0:ℝ)..1, marked β L f g M t

theorem marked_cont (l : Continuous L) (h : Continuous f) (q : Continuous g)
    (ne : ∀ s, moment β L g s ≠ 0) (p : Continuous M) :
    Continuous (marked β L f g M) :=
  (ratio_cont l (log_insert_continuous p h) q ne).sub
    ((ratio_cont l h q ne).mul (ratio_cont l (log_insert_continuous p q) q ne))

theorem moment_const (β : ℝ) (L : Config n → ℝ) (f : Config n → ℂ) (c t : ℝ) :
    moment β L (logInsertion (fun _ => c) f) t = moment β L f t * c := by
  rw [moment,moment,linkRead,linkRead,← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by dsimp only [logInsertion]; ring

theorem connected_const (β : ℝ) (L : Config n → ℝ) (f g : Config n → ℂ)
    (ne : ∀ s, moment β L g s ≠ 0) (c : ℝ) : connected β L f g (fun _ => c) = 0 := by
  have e (t : ℝ) : marked β L f g (fun _ => c) t = 0 := by
    simp only [marked,ratio,moment_const]
    have := ne t
    field_simp
  simp [connected,e]

#print axioms ThermalWords.marked
#print axioms ThermalWords.connected
#print axioms ThermalWords.marked_cont
#print axioms ThermalWords.moment_const
#print axioms ThermalWords.connected_const

end ThermalWords
end
